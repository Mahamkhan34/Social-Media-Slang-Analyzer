/*
 * ============================================================
 *   SOCIAL MEDIA SLANG ANALYZER — Lexical Analyzer in C
 *   Course  : Theory of Programming Languages (CT-367)
 *   CLO     : CLO-3 — Design lexical and syntax analyzers
 *   Language: Social Media / Gen-Z Internet English
 * ============================================================
 *
 *  DESCRIPTION OF SELECTED LANGUAGE
 *  ----------------------------------
 *  The target "language" is Social-Media / Gen-Z Internet
 *  English — an informal register used on platforms such as
 *  Twitter, Instagram, TikTok, and WhatsApp.  It is
 *  characterised by abbreviations (lol, brb), alphanumeric
 *  shorthand (gr8, b4, 2day), contracted words (wanna, gonna),
 *  and cultural slang (lit, slay, bussin).  The lexical rules
 *  are well-defined enough to build a deterministic scanner.
 *
 *  SELECTED FUNCTIONALITIES
 *  -------------------------
 *  1. Tokenisation     — split raw input into word-tokens and
 *                        capture trailing punctuation.
 *  2. Keyword lookup   — map each token against a built-in
 *                        slang dictionary (100+ entries).
 *  3. Case-folding     — normalise tokens to lowercase before
 *                        lookup so "LOL" == "lol".
 *  4. Output synthesis — rebuild the sentence replacing slang
 *                        with its standard-English meaning.
 *  5. Runtime CRUD     — add, remove, and search dictionary
 *                        entries without recompiling.
 *  6. Error handling   — typed status codes, overflow guards,
 *                        input sanitisation, memory safety.
 *
 *  REGULAR EXPRESSIONS / RULES
 *  ----------------------------
 *  Token pattern  :  [A-Za-z0-9][A-Za-z0-9'\-]*
 *  Punctuation    :  any ispunct() character that is not ' (apostrophe)
 *  Whitespace skip:  [ \t\r\n]+
 *  Dictionary key :  lowercase(token)
 *  Translation    :  if key in dict  -> meaning
 *                    else            -> token kept as-is
 *
 *  ASSUMPTIONS
 *  -----------
 *  A1. Input is plain ASCII text (no Unicode / emoji).
 *  A2. A "word" may contain hyphens and apostrophes (e.g. no-cap, don't).
 *  A3. Dictionary lookup is exact-match after case-folding.
 *  A4. The program runs interactively; no file I/O is required.
 *  A5. Output buffer is capped at OUTPUT_BUF_SIZE bytes; longer
 *      sentences are truncated with a warning (not a crash).
 *
 *  LIMITATIONS
 *  -----------
 *  L1. No disambiguation: "cap" always means "lie" even if used
 *      as a hat in context.
 *  L2. Compound slang spanning multiple tokens is not handled.
 *  L3. Emoji and non-ASCII input is silently skipped.
 *  L4. Maximum single token length is MAX_TOKEN_LEN (64) chars.
 * ============================================================
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <errno.h>

/* ── Compile-time constants ─────────────────────────────────── */
#define MAX_INPUT_LEN 1024
#define MAX_TOKEN_LEN 64
#define MAX_TOKENS 256
#define DICT_INITIAL_CAP 64
#define MAX_SLANG_LEN 32
#define MAX_MEANING_LEN 128
#define OUTPUT_BUF_SIZE (MAX_INPUT_LEN * 6)

/* ── Status / error codes ───────────────────────────────────── */
typedef enum
{
    SA_OK = 0,
    SA_ERR_ALLOC = -1,
    SA_ERR_OVERFLOW = -2,
    SA_ERR_EMPTY = -3,
    SA_ERR_TOO_LONG = -4,
    SA_ERR_DUPLICATE = -5,
    SA_ERR_NOT_FOUND = -6,
    SA_ERR_NULL_ARG = -7
} SAStatus;

static const char *sa_strerror(SAStatus s)
{
    switch (s)
    {
    case SA_OK:
        return "Success";
    case SA_ERR_ALLOC:
        return "Memory allocation failed";
    case SA_ERR_OVERFLOW:
        return "Buffer overflow prevented";
    case SA_ERR_EMPTY:
        return "Input is empty or whitespace";
    case SA_ERR_TOO_LONG:
        return "Input exceeds maximum length";
    case SA_ERR_DUPLICATE:
        return "Duplicate slang entry";
    case SA_ERR_NOT_FOUND:
        return "Slang term not found";
    case SA_ERR_NULL_ARG:
        return "NULL argument passed";
    default:
        return "Unknown error";
    }
}

/* ── Data types ─────────────────────────────────────────────── */
typedef struct
{
    char slang[MAX_SLANG_LEN];
    char meaning[MAX_MEANING_LEN];
} DictEntry;

typedef struct
{
    DictEntry *entries;
    int size;
    int capacity;
} Dictionary;

/* ── Forward declarations ───────────────────────────────────── */
static SAStatus dict_init(Dictionary *dict);
static void dict_free(Dictionary *dict);
static SAStatus dict_add(Dictionary *dict, const char *slang, const char *meaning);
static SAStatus dict_remove(Dictionary *dict, const char *slang);
static int dict_find_index(const Dictionary *dict, const char *slang);
static const char *dict_lookup(const Dictionary *dict, const char *token);
static SAStatus dict_load_defaults(Dictionary *dict);

static void str_to_lower(char *str);
static SAStatus str_trim_copy(const char *src, char *dst, size_t dst_size);
static int tokenize(const char *input,
                    char tokens[][MAX_TOKEN_LEN],
                    char punct_after[]);

static SAStatus analyze(const char *input, const Dictionary *dict);
static void display_dict(const Dictionary *dict);
static void menu_add_entry(Dictionary *dict);
static void menu_remove_entry(Dictionary *dict);
static void menu_search(const Dictionary *dict);

/* ══════════════════════════════════════════════════════════════
 *  Dictionary management
 * ══════════════════════════════════════════════════════════════ */

static SAStatus dict_init(Dictionary *dict)
{
    if (!dict)
        return SA_ERR_NULL_ARG;
    dict->entries = (DictEntry *)malloc(DICT_INITIAL_CAP * sizeof(DictEntry));
    if (!dict->entries)
    {
        fprintf(stderr, "[ERROR] dict_init: %s (errno=%d)\n",
                sa_strerror(SA_ERR_ALLOC), errno);
        return SA_ERR_ALLOC;
    }
    dict->size = 0;
    dict->capacity = DICT_INITIAL_CAP;
    return SA_OK;
}

static void dict_free(Dictionary *dict)
{
    if (dict)
    {
        free(dict->entries);
        dict->entries = NULL;
        dict->size = 0;
        dict->capacity = 0;
    }
}

static SAStatus dict_grow(Dictionary *dict)
{
    int new_cap = dict->capacity * 2;
    DictEntry *tmp = (DictEntry *)realloc(dict->entries,
                                          (size_t)new_cap * sizeof(DictEntry));
    if (!tmp)
    {
        fprintf(stderr, "[ERROR] dict_grow: %s\n", sa_strerror(SA_ERR_ALLOC));
        return SA_ERR_ALLOC;
    }
    dict->entries = tmp;
    dict->capacity = new_cap;
    return SA_OK;
}

static SAStatus dict_add(Dictionary *dict, const char *slang, const char *meaning)
{
    if (!dict || !slang || !meaning)
        return SA_ERR_NULL_ARG;
    if (strlen(slang) >= MAX_SLANG_LEN)
        return SA_ERR_OVERFLOW;
    if (strlen(meaning) >= MAX_MEANING_LEN)
        return SA_ERR_OVERFLOW;
    if (dict_find_index(dict, slang) >= 0)
        return SA_ERR_DUPLICATE;
    if (dict->size >= dict->capacity)
    {
        SAStatus st = dict_grow(dict);
        if (st != SA_OK)
            return st;
    }
    strncpy(dict->entries[dict->size].slang, slang, MAX_SLANG_LEN - 1);
    strncpy(dict->entries[dict->size].meaning, meaning, MAX_MEANING_LEN - 1);
    dict->entries[dict->size].slang[MAX_SLANG_LEN - 1] = '\0';
    dict->entries[dict->size].meaning[MAX_MEANING_LEN - 1] = '\0';
    dict->size++;
    return SA_OK;
}

static SAStatus dict_remove(Dictionary *dict, const char *slang)
{
    if (!dict || !slang)
        return SA_ERR_NULL_ARG;
    int idx = dict_find_index(dict, slang);
    if (idx < 0)
        return SA_ERR_NOT_FOUND;
    for (int i = idx; i < dict->size - 1; i++)
        dict->entries[i] = dict->entries[i + 1];
    dict->size--;
    return SA_OK;
}

static int dict_find_index(const Dictionary *dict, const char *slang)
{
    if (!dict || !slang)
        return -1;
    char lower[MAX_SLANG_LEN];
    strncpy(lower, slang, MAX_SLANG_LEN - 1);
    lower[MAX_SLANG_LEN - 1] = '\0';
    str_to_lower(lower);
    for (int i = 0; i < dict->size; i++)
        if (strcmp(dict->entries[i].slang, lower) == 0)
            return i;
    return -1;
}

static const char *dict_lookup(const Dictionary *dict, const char *token)
{
    int idx = dict_find_index(dict, token);
    return (idx >= 0) ? dict->entries[idx].meaning : NULL;
}

/* ── Load built-in slang entries ────────────────────────────── */
static SAStatus dict_load_defaults(Dictionary *dict)
{
#define SADD(s, m)                                                              \
    do                                                                          \
    {                                                                           \
        SAStatus _st = dict_add(dict, s, m);                                    \
        if (_st != SA_OK && _st != SA_ERR_DUPLICATE)                            \
        {                                                                       \
            fprintf(stderr, "[ERROR] loading '%s': %s\n", s, sa_strerror(_st)); \
            return _st;                                                         \
        }                                                                       \
    } while (0)

    /* --- Acronyms / Abbreviations --- */
    SADD("lol", "laugh out loud");
    SADD("lmao", "laughing my ass off");
    SADD("rofl", "rolling on the floor laughing");
    SADD("brb", "be right back");
    SADD("bbl", "be back later");
    SADD("ttyl", "talk to you later");
    SADD("ttys", "talk to you soon");
    SADD("idk", "i don't know");
    SADD("idc", "i don't care");
    SADD("imo", "in my opinion");
    SADD("imho", "in my honest opinion");
    SADD("ngl", "not gonna lie");
    SADD("tbh", "to be honest");
    SADD("omg", "oh my god");
    SADD("omfg", "oh my freaking god");
    SADD("wtf", "what the heck");
    SADD("smh", "shaking my head");
    SADD("fwiw", "for what it's worth");
    SADD("afk", "away from keyboard");
    SADD("irl", "in real life");
    SADD("dm", "direct message");
    SADD("pm", "private message");
    SADD("ikr", "i know right");
    SADD("rn", "right now");
    SADD("atm", "at the moment");
    SADD("btw", "by the way");
    SADD("fyi", "for your information");
    SADD("jk", "just kidding");
    SADD("nvm", "never mind");
    SADD("thx", "thanks");
    SADD("ty", "thank you");
    SADD("yw", "you're welcome");
    SADD("np", "no problem");

    /* --- Alphanumeric shorthand --- */
    SADD("gr8", "great");
    SADD("b4", "before");
    SADD("2day", "today");
    SADD("2nite", "tonight");
    SADD("u", "you");
    SADD("ur", "your");
    SADD("r", "are");

    /* --- Contracted / informal words --- */
    SADD("wanna", "want to");
    SADD("gonna", "going to");
    SADD("gotta", "got to");
    SADD("kinda", "kind of");
    SADD("sorta", "sort of");
    SADD("dunno", "don't know");
    SADD("lemme", "let me");
    SADD("gimme", "give me");
    SADD("tryna", "trying to");
    SADD("hafta", "have to");
    SADD("finna", "going to");
    SADD("bro", "brother");

    /* --- Cultural / Gen-Z slang --- */
    SADD("lit", "amazing");
    SADD("sus", "suspicious");
    SADD("fam", "friend");
    SADD("goat", "greatest of all time");
    SADD("flex", "show off");
    SADD("vibe", "feeling or atmosphere");
    SADD("slay", "do something brilliantly");
    SADD("bet", "okay agreed");
    SADD("cap", "lie");
    SADD("nocap", "no lie");
    SADD("no-cap", "no lie");
    SADD("lowkey", "subtly or secretly");
    SADD("highkey", "openly or obviously");
    SADD("salty", "bitter or upset");
    SADD("snatched", "looking perfect");
    SADD("woke", "socially aware");
    SADD("yeet", "throw with force");
    SADD("yolo", "you only live once");
    SADD("fomo", "fear of missing out");
    SADD("simp", "someone who over-admires another");
    SADD("stan", "dedicated fan");
    SADD("tea", "gossip");
    SADD("ship", "support a romantic pair");
    SADD("oof", "expression of awkwardness or pain");
    SADD("periodt", "end of discussion");
    SADD("bussin", "extremely delicious or good");
    SADD("hits", "feels great");
    SADD("slaps", "is really good");
    SADD("extra", "over the top");
    SADD("clout", "social influence");
    SADD("ratio", "getting more dislikes than likes");
    SADD("ghosted", "was ignored suddenly");
    SADD("mood", "relatable feeling");
    SADD("vibes", "feelings or energy");
    SADD("facts", "that is completely true");
    SADD("fire", "excellent or impressive");
    SADD("drip", "stylish outfit");
    SADD("cancelled", "publicly condemned");
    SADD("deadass", "seriously or for real");
    SADD("based", "having a strong independent opinion");
    SADD("cringe", "embarrassingly awkward");
    SADD("boujee", "luxurious or high-class");
    SADD("pressed", "overly bothered or upset");
    SADD("triggered", "emotionally upset");
    SADD("snack", "an attractive person");
    SADD("dope", "really cool");
    SADD("chill", "relax");
    SADD("hyped", "very excited");
    SADD("legit", "legitimate or real");
    SADD("sketch", "suspicious or shady");
    SADD("savage", "brutally honest or ruthless");
    SADD("finesse", "skillfully manipulate");
    SADD("caught", "exposed in a lie");
    SADD("rizz", "natural charm or charisma");
    SADD("slay", "do something brilliantly");
    SADD("understood", "that makes sense");
    SADD("lowkey", "subtly or secretly");

#undef SADD
    return SA_OK;
}

/* ══════════════════════════════════════════════════════════════
 *  String utilities
 * ══════════════════════════════════════════════════════════════ */

static void str_to_lower(char *str)
{
    if (!str)
        return;
    for (int i = 0; str[i]; i++)
        str[i] = (char)tolower((unsigned char)str[i]);
}

static SAStatus str_trim_copy(const char *src, char *dst, size_t dst_size)
{
    if (!src || !dst)
        return SA_ERR_NULL_ARG;
    while (*src && isspace((unsigned char)*src))
        src++;
    size_t len = strlen(src);
    while (len > 0 && isspace((unsigned char)src[len - 1]))
        len--;
    if (len == 0)
        return SA_ERR_EMPTY;
    if (len >= dst_size)
        return SA_ERR_OVERFLOW;
    strncpy(dst, src, len);
    dst[len] = '\0';
    return SA_OK;
}

/* ══════════════════════════════════════════════════════════════
 *  Tokenizer
 *  Rule: token = [A-Za-z0-9][A-Za-z0-9'\-]*
 * ══════════════════════════════════════════════════════════════ */
static int tokenize(const char *input,
                    char tokens[][MAX_TOKEN_LEN],
                    char punct_after[])
{
    int count = 0, i = 0;
    int len = (int)strlen(input);

    while (i < len && count < MAX_TOKENS)
    {
        while (i < len && isspace((unsigned char)input[i]))
            i++;
        if (i >= len)
            break;

        int start = i;
        while (i < len && (isalnum((unsigned char)input[i]) || input[i] == '-' || input[i] == '\''))
            i++;

        if (i == start)
        {
            i++;
            continue;
        }

        int word_len = i - start;
        if (word_len >= MAX_TOKEN_LEN)
            word_len = MAX_TOKEN_LEN - 1;

        strncpy(tokens[count], input + start, (size_t)word_len);
        tokens[count][word_len] = '\0';

        if (i < len && ispunct((unsigned char)input[i]) && input[i] != '\'')
            punct_after[count] = input[i++];
        else
            punct_after[count] = '\0';

        count++;
    }
    return count;
}

/* ══════════════════════════════════════════════════════════════
 *  Core lexical analysis
 * ══════════════════════════════════════════════════════════════ */
static SAStatus analyze(const char *input, const Dictionary *dict)
{
    if (!input || !dict)
        return SA_ERR_NULL_ARG;

    /* 1 — Sanitise */
    char clean[MAX_INPUT_LEN];
    SAStatus st = str_trim_copy(input, clean, sizeof(clean));
    if (st == SA_ERR_EMPTY)
    {
        printf("  [!] %s\n\n", sa_strerror(SA_ERR_EMPTY));
        return st;
    }
    if (st == SA_ERR_OVERFLOW)
    {
        printf("  [!] %s (limit: %d chars)\n\n",
               sa_strerror(SA_ERR_TOO_LONG), MAX_INPUT_LEN - 1);
        return st;
    }
    if (st != SA_OK)
        return st;

    /* 2 — Tokenise */
    char tokens[MAX_TOKENS][MAX_TOKEN_LEN];
    char punct_after[MAX_TOKENS];
    memset(punct_after, 0, sizeof(punct_after));
    int count = tokenize(clean, tokens, punct_after);
    if (count == 0)
    {
        printf("  [!] No tokens found.\n\n");
        return SA_ERR_EMPTY;
    }

    /* 3 — Build translated output (overflow-safe) */
    char output[OUTPUT_BUF_SIZE];
    size_t remaining = sizeof(output) - 1;
    output[0] = '\0';

#define SAFE_APPEND(s)                                                   \
    do                                                                   \
    {                                                                    \
        size_t _n = strlen(s);                                           \
        if (_n > remaining)                                              \
        {                                                                \
            fprintf(stderr, "[WARN] Output buffer full; truncating.\n"); \
            goto print_results;                                          \
        }                                                                \
        strncat(output, (s), remaining);                                 \
        remaining -= _n;                                                 \
    } while (0)

    printf("\n==========================================================\n");
    printf("                    LEXICAL ANALYSIS\n");
    printf("==========================================================\n");
    printf("  %-4s  %-18s  %-30s\n", "#", "TOKEN", "INTERPRETATION");
    printf("----------------------------------------------------------\n");

    for (int i = 0; i < count; i++)
    {
        char lower_token[MAX_TOKEN_LEN];
        strncpy(lower_token, tokens[i], MAX_TOKEN_LEN - 1);
        lower_token[MAX_TOKEN_LEN - 1] = '\0';
        str_to_lower(lower_token);

        const char *meaning = dict_lookup(dict, lower_token);
        if (meaning)
        {
            printf("  %-4d  %-18s  %-30s\n", i + 1, tokens[i], meaning);
            SAFE_APPEND(meaning);
        }
        else
        {
            printf("  %-4d  %-18s  %-30s\n", i + 1, tokens[i], "[kept as-is]");
            SAFE_APPEND(tokens[i]);
        }
        if (punct_after[i])
        {
            char p[2] = {punct_after[i], '\0'};
            SAFE_APPEND(p);
        }
        if (i < count - 1)
            SAFE_APPEND(" ");
    }

print_results:
#undef SAFE_APPEND
    printf("==========================================================\n");
    printf("\n  Input  : %s\n", clean);
    printf("  Output : %s\n\n", output);
    return SA_OK;
}

/* ══════════════════════════════════════════════════════════════
 *  Display / menu helpers
 * ══════════════════════════════════════════════════════════════ */
static void display_dict(const Dictionary *dict)
{
    printf("\n==========================================================\n");
    printf("           SLANG DICTIONARY (%d entries)\n", dict->size);
    printf("==========================================================\n");
    printf("  %-16s  %-40s\n", "SLANG", "MEANING");
    printf("----------------------------------------------------------\n");
    for (int i = 0; i < dict->size; i++)
        printf("  %-16s  %-40s\n", dict->entries[i].slang, dict->entries[i].meaning);
    printf("==========================================================\n\n");
}

static void menu_add_entry(Dictionary *dict)
{
    char slang[MAX_SLANG_LEN], meaning[MAX_MEANING_LEN], raw[MAX_MEANING_LEN + 16];
    printf("\n  Enter slang term  : ");
    if (!fgets(raw, sizeof(raw), stdin))
        return;
    SAStatus st = str_trim_copy(raw, slang, sizeof(slang));
    if (st == SA_ERR_EMPTY)
    {
        printf("  [!] Slang cannot be empty.\n\n");
        return;
    }
    if (st == SA_ERR_OVERFLOW)
    {
        printf("  [!] Slang too long (max %d).\n\n", MAX_SLANG_LEN - 1);
        return;
    }
    str_to_lower(slang);
    printf("  Enter meaning     : ");
    if (!fgets(raw, sizeof(raw), stdin))
        return;
    st = str_trim_copy(raw, meaning, sizeof(meaning));
    if (st == SA_ERR_EMPTY)
    {
        printf("  [!] Meaning cannot be empty.\n\n");
        return;
    }
    if (st == SA_ERR_OVERFLOW)
    {
        printf("  [!] Meaning too long (max %d).\n\n", MAX_MEANING_LEN - 1);
        return;
    }
    st = dict_add(dict, slang, meaning);
    if (st == SA_OK)
        printf("  [+] '%s' added successfully.\n\n", slang);
    else if (st == SA_ERR_DUPLICATE)
        printf("  [!] '%s' already exists.\n\n", slang);
    else
        printf("  [ERROR] %s\n\n", sa_strerror(st));
}

static void menu_remove_entry(Dictionary *dict)
{
    char slang[MAX_SLANG_LEN], raw[MAX_SLANG_LEN + 8];
    printf("\n  Enter slang to remove: ");
    if (!fgets(raw, sizeof(raw), stdin))
        return;
    SAStatus st = str_trim_copy(raw, slang, sizeof(slang));
    if (st == SA_ERR_EMPTY)
    {
        printf("  [!] Input is empty.\n\n");
        return;
    }
    str_to_lower(slang);
    st = dict_remove(dict, slang);
    if (st == SA_OK)
        printf("  [-] '%s' removed.\n\n", slang);
    else if (st == SA_ERR_NOT_FOUND)
        printf("  [!] '%s' not found.\n\n", slang);
    else
        printf("  [ERROR] %s\n\n", sa_strerror(st));
}

static void menu_search(const Dictionary *dict)
{
    char slang[MAX_SLANG_LEN], raw[MAX_SLANG_LEN + 8];
    printf("\n  Enter slang to search: ");
    if (!fgets(raw, sizeof(raw), stdin))
        return;
    SAStatus st = str_trim_copy(raw, slang, sizeof(slang));
    if (st == SA_ERR_EMPTY)
    {
        printf("  [!] Input is empty.\n\n");
        return;
    }
    str_to_lower(slang);
    const char *meaning = dict_lookup(dict, slang);
    if (meaning)
        printf("  [*] '%s'  =>  %s\n\n", slang, meaning);
    else
        printf("  [!] '%s' not found.\n\n", slang);
}

/* ══════════════════════════════════════════════════════════════
 *  Entry point
 * ══════════════════════════════════════════════════════════════ */
int main(void)
{
    setbuf(stdout, NULL);

    Dictionary dict;
    if (dict_init(&dict) != SA_OK)
    {
        fprintf(stderr, "[FATAL] Failed to initialise dictionary.\n");
        return EXIT_FAILURE;
    }
    if (dict_load_defaults(&dict) != SA_OK)
    {
        fprintf(stderr, "[FATAL] Failed to load default entries.\n");
        dict_free(&dict);
        return EXIT_FAILURE;
    }

    char input[MAX_INPUT_LEN];
    int choice;

    printf("==========================================================\n");
    printf("         SOCIAL MEDIA SLANG ANALYZER v2.0\n");
    printf("    Lexical Analyzer -- CT-367 Theory of Programming Languages\n");
    printf("==========================================================\n\n");

    while (1)
    {
        printf("----------------------------------------------------------\n");
        printf("  [1] Analyze a sentence\n");
        printf("  [2] Show full slang dictionary\n");
        printf("  [3] Search a slang term\n");
        printf("  [4] Add a custom slang entry\n");
        printf("  [5] Remove a slang entry\n");
        printf("  [6] Exit\n");
        printf("----------------------------------------------------------\n");
        printf("  Enter choice: ");

        if (scanf("%d", &choice) != 1)
        {
            int c;
            while ((c = getchar()) != '\n' && c != EOF)
                ;
            printf("  [!] Invalid input -- please enter a number.\n\n");
            continue;
        }
        {
            int c;
            while ((c = getchar()) != '\n' && c != EOF)
                ;
        }

        switch (choice)
        {
        case 1:
            printf("\n  Enter sentence: ");
            if (!fgets(input, sizeof(input), stdin))
                break;
            analyze(input, &dict);
            break;
        case 2:
            display_dict(&dict);
            break;
        case 3:
            menu_search(&dict);
            break;
        case 4:
            menu_add_entry(&dict);
            break;
        case 5:
            menu_remove_entry(&dict);
            break;
        case 6:
            printf("\n  Bye! Stay lit!\n\n");
            dict_free(&dict);
            return EXIT_SUCCESS;
        default:
            printf("  [!] Invalid choice. Enter 1-6.\n\n");
        }
    }

    dict_free(&dict);
    return EXIT_SUCCESS;
}