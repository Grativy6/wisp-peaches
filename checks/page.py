"""Generate the offline reader from recorded VM frames and check each Boolean write."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
WORDS = (76657, 76766, 79105, 79324, 76656, 76661)
INPUTS = ("00", "01", "10", "11")
PAIRS = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))


def frames():
    records = json.loads((ROOT / "checks" / "traces.json").read_bytes())
    if set(records) != set(map(str, WORDS)):
        raise ValueError("Word set changed")
    for word in WORDS:
        group = records[str(word)]
        if set(group) != set(INPUTS):
            raise ValueError("Input set changed")
        for ab in INPUTS:
            state = [int(ab[0]), int(ab[1]), 0]
            steps = []
            for index in range(3, -1, -1):
                digit = word // (18**index) % 18
                cell, pair = divmod(digit, 6)
                x, y = PAIRS[pair]
                state[cell] = int(not (state[x] and state[y]))
                steps.append([digit] + state)
            if steps != group[ab]:
                raise ValueError(f"Trace changed for {word} on {ab}")
    return records


def build(records):
    data = json.dumps(records, separators=(",", ":"), sort_keys=True)
    template = (ROOT / "examples" / "panel.html.in").read_text(encoding="utf8")
    if template.count("@@ROWS@@") != 1:
        raise ValueError("Expected one data slot")
    return template.replace("@@ROWS@@", data.replace("<", r"\u003c")).encode()


def verify():
    data = frames()
    if build(data) != (ROOT / "examples" / "index.html").read_bytes():
        raise ValueError("Reader differs from checked traces")
    print("PASS offline reader and 96 post-write states")
    return data


if __name__ == "__main__":
    if sys.argv[1:] == ["--render"]:
        sys.stdout.buffer.write(build(frames()))
    elif not sys.argv[1:]:
        verify()
    else:
        raise SystemExit("Use --render for HTML on standard output.")
