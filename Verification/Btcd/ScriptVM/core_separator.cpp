// Cross-check the Tapscript opcode ordinal at the Bitcoin Core interpreter boundary.
#include <script/interpreter.h>
#include <script/script.h>
#include <script/script_error.h>

#include <cstdint>
#include <cstdio>
#include <vector>

int main()
{
    struct Case {
        const char* name;
        std::vector<unsigned char> bytes;
        uint32_t position;
    };
    const Case cases[]{
        {"first opcode", {0xab}, 0},
        {"two-byte push", {0x02, 0xaa, 0xbb, 0xab}, 1},
        {"inactive separator", {0x00, 0x63, 0xab, 0x68}, 0xffffffff},
        {"separator after inactive branch", {0x00, 0x63, 0xab, 0x68, 0xab}, 4},
    };
    for (const auto& test : cases) {
        ScriptExecutionData state{};
        ScriptError error{};
        std::vector<std::vector<unsigned char>> stack;
        const CScript script{test.bytes.begin(), test.bytes.end()};
        if (!EvalScript(stack, script, SCRIPT_VERIFY_NONE, BaseSignatureChecker{},
                        SigVersion::TAPSCRIPT, state, &error) ||
            error != SCRIPT_ERR_OK || !state.m_codeseparator_pos_init ||
            state.m_codeseparator_pos != test.position) {
            std::fprintf(stderr, "Unexpected EvalScript result for %s\n", test.name);
            return 1;
        }
        std::printf("%s: %u\n", test.name, state.m_codeseparator_pos);
    }
}
