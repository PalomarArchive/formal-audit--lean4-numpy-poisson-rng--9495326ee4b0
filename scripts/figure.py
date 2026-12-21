"""Draw the acceptance errors at rate 26 in the coordinates of Section 2."""

from math import exp, factorial, sqrt

b = 0.931 + 2.53 * sqrt(26)
a = 0.02483 * b - 0.059
M = 1.1239 + 1.1328 / (b - 3.4)
v = 0.9277 - 3.6224 / (b - 2)


def edge(k):
    d = b / 2 - 2 * a - abs(k + 1 - 26.43)
    return (d + sqrt(d * d + 4 * a * b)) / (2 * b)


def mass(k):
    return exp(-26) * 26**k / factorial(k) / M


def label(x, y, text, size=16, color="#334d62", anchor="middle", weight=400):
    print(
        f'<text x="{x}" y="{y}" fill="{color}" text-anchor="{anchor}" '
        f'font-size="{size}" font-weight="{weight}">{text}</text>'
    )


def line(x, y, x2, y2, color="#dce4e8", width=1):
    print(
        f'<path d="M{x:.2f},{y:.2f} L{x2:.2f},{y2:.2f}" '
        f'stroke="{color}" stroke-width="{width}"/>'
    )


def panel(left, k, title, color, fill, lo, hi, bottom, top, threshold, ticks):
    width = 370
    x0, x1 = left, left + width

    def y(h):
        return 258 - 178 * (h - bottom) / (top - bottom)

    label(left, 36, f"Bin {k}", 23, "#132f47", "start", 700)
    label(left, 61, title, 17, color, "start", 600)
    for t in ticks:
        line(x0, y(t), x1, y(t))
        label(x0 - 10, round(y(t) + 5), f"{t:.3f}", 15, anchor="end")

    points = []
    for i in range(51):
        s = lo + (hi - lo) * i / 50
        h = mass(k) * (b + a / s**2)
        points.append(f"{x0 + i * width / 50:.2f},{y(h):.2f}")
    curve = " ".join(points)
    level = y(threshold)
    print(
        f'<polygon points="{x0},{level:.2f} {curve} {x1},{level:.2f}" fill="{fill}"/>'
    )
    print(
        f'<polyline points="{curve}" stroke="#193953" stroke-width="3.5" fill="none"/>'
    )
    line(x0, level, x1, level, color, 3.5)
    middle = 0.0701 if k == 16 else 0.0683
    at = x0 + (middle - lo) * width / (hi - lo)
    h = mass(k) * (b + a / middle**2)
    line(at, level, at, y(h), color, 2)
    for yy in [level, y(h)]:
        print(f'<circle cx="{at:.2f}" cy="{yy:.2f}" r="4.5" fill="{color}"/>')
    line(x0, 258, x1, 258, "#91a2af")
    for xx, s, fmt, anchor in [
        (x0, lo, 6, "start"),
        (at, middle, 4, "middle" if k == 16 else "start"),
        (x1, hi, 6, "end"),
    ]:
        line(xx, 258, xx, 264, "#91a2af")
        label(round(xx), 284, f"{s:.{fmt}f}", 15, anchor=anchor)
    label(left + width / 2, 312, "s = ½ − |u|", 17)


print("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 992 336" role="img"
     aria-labelledby="title desc" font-family="DejaVu Sans, sans-serif">
<title id="title">Acceptance heights at rate 26 with shift 0.43</title>
<desc id="desc">On the left, the shortcut adds the shaded area above the prescribed
height. On the right, the cap removes the shaded area above height one.
Vertical segments mark the rational test coordinates.</desc>
<rect width="992" height="336" rx="12" fill="#f8fafb"/>""")
panel(
    76,
    16,
    "Gain from the shortcut",
    "#05766b",
    "#b7e5dc",
    0.07,
    edge(16),
    0.618,
    0.622,
    v,
    [0.618, 0.620, 0.622],
)
panel(
    578,
    35,
    "Loss at the unit cap",
    "#ad4a15",
    "#ffdabd",
    edge(35),
    sqrt(a * mass(35) / (1 - b * mass(35))),
    0.9995,
    1.0045,
    1,
    [1, 1.002, 1.004],
)
print("</svg>")
