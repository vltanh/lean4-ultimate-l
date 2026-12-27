#!/usr/bin/env python3
"""Write the import lines of `scripts/Audit.lean` and `scripts/ChallengeDefs.lean`.

Both scripts see the proofs of a module only through its own `import all` line. This script writes one such line for every module of the library, for
the Solution (in the audit only), and for every module of the packages (SetModel, DerivedModel, Larson2012, Woodin2019) that the library imports,
directly or through other modules. The Challenge is never imported: it holds a copy of the definitions under the library's names.

    python3 scripts/audit_imports.py           # rewrite the lines
    python3 scripts/audit_imports.py --check   # exit 1 if a line is missing or superfluous
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ROOTS = {'UltimateL': ROOT, 'SetModel': ROOT / '.lake/packages/SetModel',
         'DerivedModel': ROOT / '.lake/packages/DerivedModel',
         'Larson2012': ROOT / '.lake/packages/Larson2012',
         'Woodin2019': ROOT / '.lake/packages/Woodin2019'}
SOLUTION = 'UltimateL.Solution'
IMPORT = re.compile(r'^(?:public )?(?:meta )?import (?:all )?((?:' + '|'.join(ROOTS) + r')\.\S+)')


def path_of(module: str) -> Path:
    if module == SOLUTION:
        return ROOT / 'palomar/UltimateL/Solution.lean'
    return ROOTS[module.split('.')[0]] / (module.replace('.', '/') + '.lean')


def closure(modules: list[str]) -> list[str]:
    """The modules, and those of these libraries that they import, directly or not."""
    seen, stack = set(), list(modules)
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        for line in path_of(m).read_text().splitlines():
            hit = IMPORT.match(line)
            if hit:
                stack.append(hit.group(1))
    return sorted(seen)


def main() -> None:
    library = ['.'.join(p.relative_to(ROOT).with_suffix('').parts) for p in (ROOT / 'UltimateL').rglob('*.lean')]
    stale = []
    for name, modules in (('Audit', library + [SOLUTION]), ('ChallengeDefs', library)):
        path = ROOT / f'scripts/{name}.lean'
        lines = path.read_text().splitlines()
        new = [f'import all {m}' for m in closure(modules)]
        old = [i for i, line in enumerate(lines) if line.startswith('import all ')]
        start = old[0] if old else next(i for i, line in enumerate(lines) if 'import Lean' in line) + 1
        rest = [line for line in lines if not line.startswith('import all ')]
        text = '\n'.join(rest[:start] + new + rest[start:]) + '\n'
        if text != path.read_text():
            stale.append(path.name)
            if '--check' not in sys.argv[1:]:
                path.write_text(text)
    if '--check' in sys.argv[1:] and stale:
        sys.exit(f'{", ".join(stale)}: the import lines are not up to date: run python3 scripts/audit_imports.py')
    print('rewritten: ' + ', '.join(stale) if stale else 'the import lines are up to date')


if __name__ == '__main__':
    main()
