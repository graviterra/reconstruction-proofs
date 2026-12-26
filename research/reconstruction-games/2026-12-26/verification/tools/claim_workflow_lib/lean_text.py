"""Conservative Lean header scanning, with nested comments and string literals removed."""
from __future__ import annotations
import re
from .common import WorkflowError


def code_only(text: str) -> str:
    output = list(text)
    index, depth = 0, 0
    while index < len(text):
        if depth:
            if text.startswith("/-", index):
                output[index:index + 2] = "  "; depth += 1; index += 2
            elif text.startswith("-/", index):
                output[index:index + 2] = "  "; depth -= 1; index += 2
            else:
                if text[index] != "\n": output[index] = " "
                index += 1
        elif text.startswith("/-", index):
            output[index:index + 2] = "  "; depth = 1; index += 2
        elif text.startswith("--", index):
            while index < len(text) and text[index] != "\n":
                output[index] = " "; index += 1
        elif text[index] == '"':
            output[index] = " "; index += 1
            while index < len(text):
                char = text[index]; output[index] = " "
                index += 1
                if char == "\\" and index < len(text):
                    if text[index] != "\n": output[index] = " "
                    index += 1
                elif char == '"':
                    break
            else:
                raise WorkflowError("Unterminated Lean string")
        else:
            index += 1
    if depth:
        raise WorkflowError("Unterminated Lean comment")
    return "".join(output)


HEADER_END = {"module", "prelude", "public", "meta", "import", "open", "namespace", "section", "end",
              "set_option", "noncomputable", "private", "protected", "def", "theorem", "lemma", "example",
              "structure", "inductive", "class", "instance", "abbrev", "variable", "variables", "universe",
              "universes", "attribute", "export", "syntax", "macro", "elab", "initialize", "local", "infix"}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def imports(text: str) -> list[str]:
    code = code_only(text)
    offset = 0
    def whitespace(position):
        while position < len(code) and code[position].isspace(): position += 1
        return position
    offset = whitespace(offset)
    for optional in ("module", "prelude"):
        match = re.match(re.escape(optional) + r"(?=\s|$)", code[offset:])
        if match: offset = whitespace(offset + match.end())
    result = []
    # Match the installed Module.header grammar, stopping at the first body command.
    while True:
        match = re.match(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?", code[offset:])
        if match is None: return result
        offset += match.end()
        token = IDENT.match(code, offset)
        if token is None or (token.end() < len(code) and not code[token.end()].isspace()):
            raise WorkflowError("Unsupported Lean import identifier; quoted/Unicode/partial names require explicit support")
        result.append(token[0])
        offset = whitespace(token.end())


def has_kernel_assertion(text: str, theorem: str) -> bool:
    return bool(re.search(r"^assert_kernel_only " + re.escape(theorem) + r"\s*$", code_only(text), re.MULTILINE))
