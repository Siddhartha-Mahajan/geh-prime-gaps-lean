"""Copy the part of PrimeNumberTheoremAnd that a project imports into the project,
removing the blueprint annotations (LeanArchitect) so that Mathlib is the only dependency.

usage: vendor_pnt.py <pnt package dir> <project dir> <out dir> <source dir>...
"""
import os, re, sys

IMP = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)

def skip_comment(s, i):
    """s[i:i+2] == '/-' ; return index just after the matching '-/' (nested)."""
    depth, i = 1, i + 2
    while depth:
        if s.startswith('/-', i): depth += 1; i += 2
        elif s.startswith('-/', i): depth -= 1; i += 2
        else: i += 1
    return i

def skip_string(s, i):
    i += 1
    while s[i] != '"':
        i += 2 if s[i] == '\\' else 1
    return i + 1

def strip(s):
    out, i, n = [], 0, len(s)
    while i < n:
        if s.startswith('/-', i):                      # ordinary comment: copy verbatim
            j = skip_comment(s, i); out.append(s[i:j]); i = j; continue
        if s.startswith('--', i):
            j = s.find('\n', i); j = n if j < 0 else j; out.append(s[i:j]); i = j; continue
        if s[i] == '"':
            j = skip_string(s, i); out.append(s[i:j]); i = j; continue
        if s.startswith('blueprint_comment', i) and (i == 0 or s[i-1] == '\n'):
            j = i + len('blueprint_comment')
            while s[j].isspace(): j += 1
            assert s.startswith('/-', j), s[i:i+80]
            j = skip_comment(s, j)
            while j < n and s[j] in ' \t': j += 1
            if j < n and s[j] == '\n': j += 1
            i = j; continue
        if s.startswith('@[blueprint', i) and not (s[i+11].isalnum() or s[i+11] == '_'):
            j, depth, rest_at = i + 11, 1, None
            while depth:
                if s.startswith('/-', j): j = skip_comment(s, j); continue
                if s[j] == '"': j = skip_string(s, j); continue
                if s[j] in '([{': depth += 1
                elif s[j] in ')]}': depth -= 1
                elif s[j] == ',' and depth == 1 and rest_at is None: rest_at = j
                j += 1
            if rest_at is not None:                    # other attributes share the brackets
                out.append('@[' + s[rest_at+1:j-1].strip() + ']')
            else:
                while j < n and s[j] in ' \t': j += 1
                if j < n and s[j] == '\n' and (not out or out[-1].endswith('\n') or
                                               ''.join(out[-3:]).rstrip(' \t').endswith('\n')):
                    j += 1
            i = j; continue
        out.append(s[i]); i += 1
    t = ''.join(out)
    t = re.sub(r'^\s*(?:public\s+)?import Architect[ \t]*\n', '', t, flags=re.M)
    return t

def main():
    pkg, proj, outdir = sys.argv[1:4]
    start = set()
    for d in sys.argv[4:]:
        for r, _, fs in os.walk(os.path.join(proj, d)):
            for f in fs:
                if f.endswith('.lean'):
                    start |= {m for m in IMP.findall(open(os.path.join(r, f)).read())
                              if m.startswith('PrimeNumberTheoremAnd')}
    seen, todo = set(), list(start)
    while todo:
        m = todo.pop()
        if m in seen: continue
        seen.add(m)
        todo += [x for x in IMP.findall(open(f'{pkg}/{m.replace(".", "/")}.lean').read())
                 if x.startswith('PrimeNumberTheoremAnd')]
    for m in sorted(seen):
        rel = m.replace('.', '/') + '.lean'
        t = strip(open(f'{pkg}/{rel}').read())
        assert 'blueprint_comment' not in t and '@[blueprint' not in t and 'import Architect' not in t, m
        dst = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        open(dst, 'w').write(t)
    print(len(seen), 'modules copied to', outdir)

main()
