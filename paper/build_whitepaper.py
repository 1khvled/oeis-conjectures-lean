#!/usr/bin/env python3
"""Build the formal technical report on forty-one OEIS conjecture resolutions."""
import argparse
import io
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
from matplotlib import mathtext, rcParams
from matplotlib.font_manager import FontProperties
from PIL import Image as PILImage
from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER, TA_JUSTIFY, TA_RIGHT
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.units import mm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import (
    Image,
    KeepTogether,
    PageBreak,
    Paragraph,
    Preformatted,
    SimpleDocTemplate,
    Spacer,
    Table,
    TableStyle,
)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUTPUT = HERE / "oeis_conjectures_whitepaper.pdf"
TITLE = "Machine-Checked Resolutions of Forty OEIS Conjectures"
AUTHOR = "1khvled"
DATE_STR = "27 November 2026"

PAGE_W, PAGE_H = A4
MARGIN = 22 * mm
WIDTH = PAGE_W - 2 * MARGIN
INK = colors.HexColor("#161616")
MUTED = colors.HexColor("#555555")
RULE = colors.HexColor("#b9b9b9")
LINK = colors.HexColor("#243e63")

rcParams["mathtext.fontset"] = "stix"
FONT_ROOT = Path(matplotlib.get_data_path()) / "fonts" / "ttf"
for name, filename in [
    ("PaperSerif", "STIXGeneral.ttf"),
    ("PaperSerif-Bold", "STIXGeneralBol.ttf"),
    ("PaperSerif-Italic", "STIXGeneralItalic.ttf"),
    ("PaperSerif-BoldItalic", "STIXGeneralBolIta.ttf"),
    ("PaperMono", "DejaVuSansMono.ttf"),
]:
    pdfmetrics.registerFont(TTFont(name, str(FONT_ROOT / filename)))
pdfmetrics.registerFontFamily(
    "PaperSerif",
    normal="PaperSerif",
    bold="PaperSerif-Bold",
    italic="PaperSerif-Italic",
    boldItalic="PaperSerif-BoldItalic",
)
pdfmetrics.registerFontFamily(
    "PaperMono",
    normal="PaperMono",
    bold="PaperMono",
    italic="PaperMono",
    boldItalic="PaperMono",
)

styles = {
    "title": ParagraphStyle(
        "title", fontName="PaperSerif-Bold", fontSize=19.5, leading=23.5,
        alignment=TA_CENTER, spaceAfter=8, textColor=INK,
    ),
    "author": ParagraphStyle(
        "author", fontName="PaperSerif", fontSize=12.5, leading=15,
        alignment=TA_CENTER, spaceAfter=4, textColor=INK,
    ),
    "date": ParagraphStyle(
        "date", fontName="PaperSerif", fontSize=9.5, leading=12,
        alignment=TA_CENTER, spaceAfter=16, textColor=MUTED,
    ),
    "abstract_label": ParagraphStyle(
        "abstract_label", fontName="PaperSerif-Bold", fontSize=10, leading=13,
        alignment=TA_CENTER, spaceAfter=4, textColor=INK,
    ),
    "abstract": ParagraphStyle(
        "abstract", fontName="PaperSerif", fontSize=9.5, leading=12.6,
        alignment=TA_JUSTIFY, leftIndent=14, rightIndent=14, spaceAfter=14, textColor=INK,
    ),
    "body": ParagraphStyle(
        "body", fontName="PaperSerif", fontSize=10.3, leading=13.8,
        alignment=TA_JUSTIFY, spaceAfter=7.5, textColor=INK,
    ),
    "small": ParagraphStyle(
        "small", fontName="PaperSerif", fontSize=9.0, leading=11.8,
        alignment=TA_JUSTIFY, spaceAfter=6.5, textColor=INK,
    ),
    "h1": ParagraphStyle(
        "h1", fontName="PaperSerif-Bold", fontSize=12.0, leading=15.5,
        spaceBefore=9, spaceAfter=6.5, textColor=INK, keepWithNext=True,
    ),
    "h2": ParagraphStyle(
        "h2", fontName="PaperSerif-Bold", fontSize=10.5, leading=13.5,
        spaceBefore=7, spaceAfter=5, textColor=INK, keepWithNext=True,
    ),
    "code": ParagraphStyle(
        "code", fontName="PaperMono", fontSize=7.6, leading=10.0,
        leftIndent=7, rightIndent=6, spaceBefore=4, spaceAfter=8,
        borderColor=RULE, borderWidth=0.4, borderPadding=8,
        backColor=colors.HexColor("#f7f7f7"),
    ),
    "eqno": ParagraphStyle(
        "eqno", fontName="PaperSerif", fontSize=9.8, leading=12, alignment=TA_RIGHT,
    ),
    "table": ParagraphStyle(
        "table", fontName="PaperSerif", fontSize=8.7, leading=11.0, spaceAfter=0,
    ),
    "reference": ParagraphStyle(
        "reference", fontName="PaperSerif", fontSize=8.9, leading=11.6,
        leftIndent=16, firstLineIndent=-16, spaceAfter=6,
    ),
}


def p(text: str, style: str = "body") -> Paragraph:
    return Paragraph(text, styles[style])


def h(text: str) -> Paragraph:
    return p(text, "h1")


def h2(text: str) -> Paragraph:
    return p(text, "h2")


def equation(tex: str, label: str | None = None, size: float = 11.2) -> Table:
    data = io.BytesIO()
    mathtext.math_to_image(
        "$" + tex + "$",
        data,
        prop=FontProperties(size=size),
        dpi=450,
        format="png",
        color="black",
    )
    data.seek(0)
    with PILImage.open(data) as im:
        width, height = im.size
    w, ht = width / 450 * 72, height / 450 * 72
    max_width = WIDTH - 36
    if w > max_width:
        ht *= max_width / w
        w = max_width
    data.seek(0)
    graphic = Image(data, width=w, height=ht)
    graphic.hAlign = "CENTER"
    row = Table([[graphic, p(f"({label})" if label else "", "eqno")]],
                colWidths=[WIDTH - 32, 32])
    row.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
        ("ALIGN", (0, 0), (0, 0), "CENTER"),
        ("LEFTPADDING", (0, 0), (-1, -1), 0),
        ("RIGHTPADDING", (0, 0), (-1, -1), 0),
        ("TOPPADDING", (0, 0), (-1, -1), 5),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 8),
    ]))
    return row


def page_frame(canvas, doc):
    canvas.saveState()
    canvas.setTitle(TITLE)
    canvas.setAuthor(AUTHOR)
    canvas.setSubject("Machine-checked Lean 4 resolutions of forty OEIS conjectures")
    canvas.setCreator("oeis-conjectures-lean whitepaper builder")
    canvas.setFillColor(MUTED)
    canvas.setFont("PaperSerif", 8.5)
    if doc.page > 1:
        canvas.drawString(MARGIN, PAGE_H - 14.5 * mm, "OEIS Conjecture Resolutions in Lean 4")
        canvas.drawRightString(PAGE_W - MARGIN, PAGE_H - 14.5 * mm, AUTHOR)
        canvas.setStrokeColor(RULE)
        canvas.setLineWidth(0.4)
        canvas.line(MARGIN, PAGE_H - 17.5 * mm, PAGE_W - MARGIN, PAGE_H - 17.5 * mm)
    canvas.drawString(MARGIN, 12.5 * mm, f"Technical report 1.0  |  {DATE_STR}")
    canvas.drawRightString(PAGE_W - MARGIN, 12.5 * mm, str(doc.page))
    canvas.restoreState()


def build_pdf() -> None:
    doc = SimpleDocTemplate(
        str(OUTPUT),
        pagesize=A4,
        leftMargin=MARGIN,
        rightMargin=MARGIN,
        topMargin=22 * mm,
        bottomMargin=21 * mm,
        title=TITLE,
        author=AUTHOR,
    )
    story = []

    # PAGE 1: Abstract, overview, and A364906 disproof
    summary_rows = [
        [p("<b>Sequence</b>", "table"), p("<b>Conjecture</b>", "table"),
         p("<b>Verdict</b>", "table"), p("<b>Main Lean 4 Theorem</b>", "table")],
        [p("A364906", "table"), p("Positions of 1s match distinct divisor prime-index GCDs (A319319)", "table"),
         p("<b>Disproved</b>", "table"), p("<font name='PaperMono' size='8'>a364906_disproof</font>", "table")],
        [p("A362559", "table"), p("Weighted-sum divisibility invariant under partition reversal", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a362559_conjecture</font>", "table")],
        [p("A386580", "table"), p("Distinct run-length permutation iff disjoint strict partitions", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a386580_conjecture</font>", "table")],
        [p("A138904", "table"), p("Rotational symmetry counts of length-<i>n</i> binary words equal divisors", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a138904_conjecture</font>", "table")],
        [p("A368633", "table"), p("Coefficients are odd exactly at degrees 2<sup>k</sup> - 1", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a368633_conjecture</font>", "table")],
        [p("A380710", "table"), p("Coefficients are odd exactly at zero and powers of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a380710_conjecture</font>", "table")],
        [p("A326816", "table"), p("Bitwise-AND recurrence: odd iff <i>n</i> is a power of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a326816_conjecture</font>", "table")],
        [p("A368634", "table"), p("Coefficients are odd exactly at degrees 2<sup>k</sup> - 1", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a368634_conjecture</font>", "table")],
        [p("A368635", "table"), p("Coefficients are odd exactly at degrees 2<sup>k</sup> - 1", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a368635_conjecture</font>", "table")],
        [p("A368629", "table"), p("Coefficients are odd exactly at degrees 2<sup>k</sup> - 1", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a368629_conjecture</font>", "table")],
        [p("A368628", "table"), p("Coefficients are odd exactly at degrees (4<sup>k</sup> - 1)/3", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a368628_conjecture</font>", "table")],
        [p("A368626", "table"), p("Coefficients are odd exactly at degrees 2<sup>k</sup> - 1", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a368626_conjecture</font>", "table")],
        [p("A368593", "table"), p("Coefficients are odd exactly at degrees 2<sup>k</sup> - 1", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a368593_conjecture</font>", "table")],
        [p("A397588", "table"), p("Coefficients are odd exactly at powers of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a397588_conjecture</font>", "table")],
        [p("A375439", "table"), p("Coefficients are odd exactly at 3<sup>k</sup> and 2&middot;3<sup>k</sup>", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a375439_conjecture</font>", "table")],
        [p("A389540", "table"), p("Coefficients are odd exactly at powers of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a389540_conjecture</font>", "table")],
        [p("A389536", "table"), p("a(n) &equiv; 2 (mod 4) at 2<sup>p</sup>+1, else 0 (mod 4)", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a389536_conjecture</font>", "table")],
        [p("A389537", "table"), p("a(n) &equiv; 2 (mod 4) at 3&middot;2<sup>k</sup>, else 0 (mod 4), n&gt;2", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a389537_conjecture</font>", "table")],
        [p("A389542", "table"), p("a(n) &equiv; 2 (mod 4) at 2<sup>p</sup>+1, else 0 (mod 4)", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a389542_conjecture</font>", "table")],
        [p("A393170", "table"), p("a(n) odd iff n is a power of two, n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a393170_conjecture</font>", "table")],
        [p("A393173", "table"), p("a(n) odd iff n is a power of two, n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a393173_conjecture</font>", "table")],
        [p("A393850", "table"), p("a(n) odd iff n is a power of two, n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a393850_conjecture</font>", "table")],
        [p("A393856", "table"), p("a(n) odd iff n is a power of two, n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a393856_conjecture</font>", "table")],
        [p("A393857", "table"), p("a(n) &#8801; 1 (mod 6), n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a393857_conjecture</font>", "table")],
        [p("A393858", "table"), p("a(n) odd iff n is a power of two, n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a393858_conjecture</font>", "table")],
        [p("A393867", "table"), p("a(n) is odd, n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a393867_conjecture</font>", "table")],
        [p("A392208", "table"), p("a(n) even iff 3|n, n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a392208_conjecture</font>", "table")],
        [p("A392525", "table"), p("a(n) odd iff n is a power of two, n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a392525_conjecture</font>", "table")],
        [p("A177775", "table"), p("a(n) odd iff n is a power of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a177775_conjecture</font>", "table")],
        [p("A396093", "table"), p("a(2n) even; a(2n-1) even iff 5|(2n-1)", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a396093_even_even_indices</font>", "table")],
        [p("A396099", "table"), p("all terms are odd", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a396099_conjecture</font>", "table")],
        [p("A396102", "table"), p("a(n) &#8801; 1 (mod 3), n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a396102_conjecture</font>", "table")],
        [p("A229044", "table"), p("a(n) odd iff n+1 is a power of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a229044_conjecture</font>", "table")],
        [p("A397241", "table"), p("all terms are odd", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a397241_conjecture</font>", "table")],
        [p("A397242", "table"), p("a(n) odd iff n+1 is a power of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a397242_conjecture</font>", "table")],
        [p("A397244", "table"), p("a(n) odd iff n=2*m+1, m fibbinary", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a397244_conjecture</font>", "table")],
        [p("A397345", "table"), p("a(n) odd iff n+1 is a power of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a397345_conjecture</font>", "table")],
        [p("A397348", "table"), p("a(n) odd iff n+1 is a power of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a397348_conjecture</font>", "table")],
        [p("A397349", "table"), p("a(n) odd iff n is a power of two, n &gt; 0", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a397349_conjecture</font>", "table")],
        [p("A397356", "table"), p("a(n) odd iff n+1 is a power of two", "table"),
         p("<b>Proved</b>", "table"), p("<font name='PaperMono' size='8'>a397356_conjecture</font>", "table")],
    ]
    summary_table = Table(summary_rows, colWidths=[56, WIDTH - 230, 58, 116], hAlign="LEFT")
    summary_table.setStyle(TableStyle([
        ("LINEABOVE", (0, 0), (-1, 0), 0.7, INK),
        ("LINEBELOW", (0, 0), (-1, 0), 0.4, INK),
        ("LINEBELOW", (0, -1), (-1, -1), 0.7, INK),
        ("TOPPADDING", (0, 0), (-1, -1), 4.5),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 4.5),
        ("LEFTPADDING", (0, 0), (-1, -1), 4),
        ("RIGHTPADDING", (0, 0), (-1, -1), 4),
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
    ]))

    story += [
        p("Machine-Checked Resolutions of Forty-One<br/>Conjectures from the OEIS", "title"),
        p(AUTHOR, "author"),
        p(DATE_STR, "date"),
        p("Abstract", "abstract_label"),
        p(
            "We present complete, standalone Lean 4.36.0 formalizations resolving forty-one "
            "combinatorial and number-theoretic conjectures from the On-Line Encyclopedia of "
            "Integer Sequences (OEIS): <b>A364906</b> (disproved via minimal counterexample "
            "<i>n</i> = 1547 and an infinite parametric family), <b>A362559</b> (proved via an "
            "exact reversal-sum identity), <b>A386580</b> (proved via minimal-block pigeonhole "
            "merging and constructive run interleaving), <b>A138904</b> (proved via subgroup "
            "periodicity and explicit cyclic block construction), <b>A368633</b> (proved via "
            "a mod-2 Frobenius recurrence), <b>A380710</b> (proved via a mod-2 "
            "quadratic/Frobenius recurrence), <b>A326816</b> (proved by an involution "
            "pairing the terms <i>k</i> and <i>n</i> - <i>k</i> in the bitwise-AND recurrence), "
            "<b>A368634</b> (proved via even/odd bisection and a mod-2 Catalan convolution), "
            "<b>A368635</b> (proved by the same bisection/convolution argument), "
            "<b>A368629</b> (proved via bisection and Frobenius in characteristic 2), "
            "<b>A368628</b> (proved via bisection and a base-4 repunit recurrence), "
            "<b>A368626</b> (proved via bisection and Frobenius in characteristic 2), "
            "<b>A368593</b> (proved via bisection, series square root, and Frobenius in characteristic 2), "
            "<b>A397588</b> (proved via a differential-convolution parity recurrence), "
            "<b>A375439</b> (proved via a mod-2 recurrence from <i>A(x)+A(x<sup>3</sup>)</i>), "
            "<b>A389540</b> (proved via a sparse power-of-two series reversion), "
            "<b>A389536</b> (proved mod 4 via a functional-equation recurrence), "
            " <b>A389542</b> (proved mod 4 via a functional-equation recurrence), <b>A393170</b> (proved parity support from a coefficient-extraction g.f.), <b>A393173</b> (proved parity support from a coefficient-extraction g.f.), <b>A393850</b>, <b>A393856</b>, <b>A393857</b>, <b>A393858</b>, <b>A393859</b>, <b>A393867</b>, and <b>A392525</b> (proved power-of-two parity/support or congruence/all-odd claims from g.f. arguments), <b>A396099</b> (proved all terms are odd), <b>A229044</b>, <b>A397241</b> (proved all terms are odd), <b>A397242</b>, <b>A397345</b>, and <b>A397348</b> (proved parity support at 2<sup>k</sup>-1), <b>A397349</b> (proved power-of-two parity support), and <b>A397356</b> (proved parity support at 2<sup>k</sup>-1). "
            "All theorems compile in pure "
            "Lean core (<font name='PaperMono' size='8.5'>Init</font> only) with zero "
            "<font name='PaperMono' size='8.5'>sorry</font> placeholders, zero "
            "<font name='PaperMono' size='8.5'>native_decide</font>, and only standard Lean "
            "axioms (<font name='PaperMono' size='8.5'>propext</font>, "
            "<font name='PaperMono' size='8.5'>Classical.choice</font>, "
            "<font name='PaperMono' size='8.5'>Quot.sound</font>; empty axiom reports on all "
            "kernel-evaluated counterexample checks). Independent Python verification scripts "
            "and CI checks accompany the repository.",
            "abstract",
        ),
        summary_table,
        Spacer(1, 8),
        h("1. OEIS A364906 — Disproof via Counterexample n = 1547 and Infinite Family"),
        p(
            "For a positive integer <i>n</i> with prime factorization "
            "<i>n</i> = &prod;<sub><i>i</i></sub> <i>p</i><sub><i>q</i><sub><i>i</i></sub></sub>, "
            "let <i>I</i>(<i>n</i>) = [<i>q</i><sub>1</sub>, ..., <i>q<sub>t</sub></i>] denote its "
            "multiset of 1-based prime indices (so 2 &rarr; 1, 3 &rarr; 2, 5 &rarr; 3, "
            "7 &rarr; 4, 13 &rarr; 6, 17 &rarr; 7). Sequence A364906 counts nonnegative "
            "integer tuples (<i>k</i><sub>1</sub>, ..., <i>k<sub>t</sub></i>) solving"
        ),
        equation(r"\sum_{i=1}^{t} q_i k_i \;=\; \sum_{i=1}^{t} q_i.", "1"),
        p(
            "An August 2023 conjecture on A364906 asserted that A364906(<i>n</i>) = 1 if and "
            "only if <i>n</i> belongs to A319319 (all divisors <i>d</i> | <i>n</i> yield distinct "
            "prime-index GCDs gcd(<i>I</i>(<i>d</i>))). We refute this conjecture."
        ),
        p(
            "<b>Theorem 1.1 (Minimal counterexample, <font name='PaperMono' size='8.5'>"
            "a364906_disproof</font>).</b> <i>For</i> <i>n</i> = 1547 = 7 &middot; 13 &middot; 17 = "
            "<i>p</i><sub>4</sub> <i>p</i><sub>6</sub> <i>p</i><sub>7</sub>, <i>we have</i> "
            "<i>I</i>(1547) = [4, 6, 7], <i>unique linear combination</i> (1, 1, 1) <i>summing "
            "to</i> 17, <i>and colliding divisor GCDs</i> gcd(4, 7) = 1 = gcd(4, 6, 7) <i>at "
            "divisors</i> 119 <i>and</i> 1547. <i>Exhaustive Python evaluation verifies</i> "
            "<i>n</i> = 1547 <i>is minimal across all</i> 1 &le; <i>m</i> &le; 1547."
        ),
        equation(r"4k_1 + 6k_2 + 7k_3 = 17 \;\Longrightarrow\; (k_1, k_2, k_3) = (1, 1, 1),", "2"),
        p(
            "<b>Theorem 1.2 (Infinite family, <font name='PaperMono' size='8.5'>"
            "infinite_family_unique</font> &amp; <font name='PaperMono' size='8.5'>"
            "infinite_family_gcd_collision</font>).</b> <i>For every</i> <i>k</i> &ge; 3 "
            "(<i>writing</i> <i>m</i> = 2<i>k</i> + 1 &ge; 7 <i>odd</i>), "
            "<i>n<sub>k</sub></i> = 91 &middot; <i>p</i><sub>2<i>k</i>+1</sub> <i>satisfies</i> "
            "<i>I</i>(<i>n<sub>k</sub></i>) = [4, 6, <i>m</i>], <i>unique solution</i> (1, 1, 1) "
            "<i>to</i> 4<i>k</i><sub>1</sub> + 6<i>k</i><sub>2</sub> + <i>m</i> <i>k</i><sub>3</sub> "
            "= <i>m</i> + 10, <i>and colliding GCDs</i> gcd(4, <i>m</i>) = 1 = gcd(4, 6, <i>m</i>)."
        ),
        p(
            "<i>Proof sketch.</i> If <i>k</i><sub>3</sub> &ge; 3 then <i>m k</i><sub>3</sub> &ge; "
            "3(2<i>k</i> + 1) = 6<i>k</i> + 3 &gt; 2<i>k</i> + 11. If <i>k</i><sub>3</sub> = 0 or 2, "
            "the left side is even modulo 2 while the right side is 2<i>k</i> + 11 (or reduced by "
            "4<i>k</i> + 2 leaving 9 &minus; 2<i>k</i>, impossible parity). Hence <i>k</i><sub>3</sub> = 1, "
            "forcing 4<i>k</i><sub>1</sub> + 6<i>k</i><sub>2</sub> = 10, whose unique solution is (1, 1). <i>Q.E.D.</i>"
        ),
        PageBreak(),
    ]

    # PAGE 2: A362559 and A138904
    story += [
        h("2. OEIS A362559 — Proof of Partition Weighted-Sum Reversal Invariance"),
        p(
            "Conjecture A362559 (Apr 2023) states that an integer partition of <i>n</i> has "
            "one-based weighted sum divisible by <i>n</i> if and only if its reverse does. "
            "We prove this in full generality for arbitrary finite lists of natural numbers."
        ),
        equation(r"\mathrm{wsum}(y) \;=\; \sum_{i=1}^{k} i\, y_i, \qquad n = \sum_{i=1}^{k} y_i.", "3"),
        p(
            "<b>Theorem 2.1 (Reversal sum identity, <font name='PaperMono' size='8.5'>"
            "wsum_add_reverse</font>).</b> <i>For every finite list y of length k over "
            "<font name='PaperMono' size='9'>Nat</font>,</i>"
        ),
        equation(r"\mathrm{wsum}(y) + \mathrm{wsum}(\mathrm{rev}(y)) \;=\; (k + 1)\sum_{i=1}^{k} y_i.", "4"),
        p(
            "<i>Proof.</i> By structural induction on <i>y</i>. Writing <i>y</i> = <i>x</i> :: <i>xs</i> "
            "of length <i>k</i> = |<i>xs</i>| + 1, shifting the indices of <i>xs</i> gives "
            "<font name='PaperMono' size='8.5'>wsum(x :: xs) = x + wsum(xs) + sum(xs)</font>, "
            "while appending <i>x</i> at the end of <font name='PaperMono' size='8.5'>rev(xs)</font> yields "
            "<font name='PaperMono' size='8.5'>wsum(rev(xs) ++ [x]) = wsum(rev(xs)) + (|xs| + 1)x</font>. "
            "Adding and applying the inductive hypothesis simplifies directly to "
            "(|<i>xs</i>| + 2)(<i>x</i> + sum(<i>xs</i>)). <i>Q.E.D.</i>"
        ),
        p(
            "<b>Corollary 2.2 (<font name='PaperMono' size='8.5'>a362559_conjecture</font>).</b> "
            "<i>If sum(y) = n, then n | wsum(y) iff n | wsum(rev(y)), because n trivially divides "
            "(k + 1)n.</i>"
        ),
        Spacer(1, 6),
        h("3. OEIS A138904 — Proof of Binary Rotational Symmetry Counts"),
        p(
            "Conjecture 1 on OEIS A138904 (Apr 2008) asserts that among positive integers whose "
            "binary expansions have exact length <i>n</i> &ge; 1 (that is, binary words "
            "<i>w</i> &isin; {0, 1}<sup><i>n</i></sup> with leading bit <i>w</i>[0] = 1), "
            "the attainable cyclic rotational symmetry counts rotCount(<i>w</i>) = "
            "|{0 &le; <i>k</i> &lt; <i>n</i> : rotLeft(<i>w</i>, <i>k</i>) = <i>w</i>}| coincide "
            "exactly with the positive divisors of <i>n</i>."
        ),
        equation(r"\left\{\mathrm{rotCount}(w) : w \in \{0,1\}^n,\ w_0 = 1\right\} \;=\; \{d \in \mathbb{N} : 1 \leq d,\ d \mid n\}.", "5", 10.6),
        p(
            "<b>Theorem 3.1 (Full characterization, <font name='PaperMono' size='8.5'>"
            "a138904_conjecture</font>).</b> <i>For every</i> <i>n</i> &ge; 1 <i>and every</i> "
            "<i>d</i>, <i>there exists a valid length-</i><i>n</i> <i>binary expansion</i> <i>w</i> "
            "<i>with</i> rotCount(<i>w</i>) = <i>d</i> <i>if and only if</i> <i>d</i> &ge; 1 "
            "<i>and</i> <i>d</i> | <i>n</i>."
        ),
        p(
            "<i>Proof summary (formalized in <font name='PaperMono' size='8.5'>A138904.lean</font>).</i> "
            "(1) <i>Necessity</i> (<font name='PaperMono' size='8.5'>rotCount_dvd</font>): "
            "Indexing proves <font name='PaperMono' size='8.5'>rotLeft w (a + b) = rotLeft (rotLeft w a) b</font> "
            "and <font name='PaperMono' size='8.5'>rotLeft w n = w</font>. Taking the least positive symmetry shift "
            "<i>p</i> &isin; {1, ..., <i>n</i>} gives rotLeft(<i>w</i>, <i>k</i>) = <i>w</i> iff <i>p</i> | <i>k</i> "
            "via Euclidean division (a non-zero remainder <i>k</i> mod <i>p</i> would contradict minimality). "
            "Thus <i>p</i> | <i>n</i> and counting multiples of <i>p</i> below <i>n</i> gives "
            "rotCount(<i>w</i>) = <i>n</i> / <i>p</i>, which divides <i>n</i>. "
            "(2) <i>Sufficiency</i> (<font name='PaperMono' size='8.5'>rotCount_blockWord</font>): "
            "Given <i>n</i> = <i>d</i> &middot; <i>p</i> (<i>d</i>, <i>p</i> &ge; 1), define the "
            "explicit binary word"
        ),
        equation(r"w_{d,p} \;=\; \left(1\,0^{p-1}\right)^d \;\in\; \{0,1\}^n.", "6"),
        p(
            "Its first bit is 1, its <i>i</i>-th bit is 1 iff <i>p</i> | <i>i</i>, and "
            "rotLeft(<i>w<sub>d,p</sub></i>, <i>k</i>) = <i>w<sub>d,p</sub></i> iff <i>p</i> | <i>k</i>, "
            "yielding exactly <i>d</i> rotational symmetries. <i>Q.E.D.</i>"
        ),
        PageBreak(),
    ]

    # PAGE 3: A386580 + Formal Verification & Axiom Audit
    story += [
        h("4. OEIS A386580 — Equivalence of Distinct Run Lengths and Disjoint Strict Partitions"),
        p(
            "Conjecture A386580 (Aug 2025) asserts that a normal multiset with positive symbol "
            "multiplicities <i>c</i> = [<i>c</i><sub>0</sub>, ..., <i>c</i><sub><i>m</i>&minus;1</sub>] "
            "admits a permutation &pi; whose maximal contiguous run lengths are all pairwise distinct "
            "if and only if there exists a family of strict partitions "
            "<i>P</i><sub>0</sub>, ..., <i>P</i><sub><i>m</i>&minus;1</sub> (all parts &ge; 1, distinct "
            "both within each <i>P<sub>i</sub></i> and pairwise across all <i>i</i> &ne; <i>j</i>) "
            "with sum(<i>P<sub>i</sub></i>) = <i>c<sub>i</sub></i>."
        ),
        p(
            "<b>Theorem 4.1 (<font name='PaperMono' size='8.5'>a386580_conjecture</font>).</b> "
            "<i>For every multiplicity list</i> <i>cs</i> <i>over</i> "
            "<font name='PaperMono' size='9'>Nat</font>, "
            "<font name='PaperMono' size='8.5'>HasDistinctRunPerm cs</font> &harr; "
            "<font name='PaperMono' size='8.5'>HasDisjointStrictParts cs</font>."
        ),
        p(
            "<i>Proof summary (formalized in <font name='PaperMono' size='8.5'>A386580.lean</font>).</i> "
            "(&rarr;) Grouping the run lengths of any valid permutation &pi; by symbol "
            "directly partitions its distinct run-length multiset into disjoint strict partitions summing to <i>c<sub>i</sub></i>. "
            "(&larr;) Starting from any disjoint strict partition family <i>P</i> with total block count "
            "<i>T</i> = &sum;<sub><i>i</i></sub> |<i>P<sub>i</sub></i>|, induce on <i>T</i>:"
        ),
        equation(r"2|P_k| \geq T + 2 \;\Longrightarrow\; |P_k| - 1 > T - |P_k| = \sum_{j \ne k}|P_j|.", "7", 10.6),
        p(
            "Let <i>m</i> = max(<i>P<sub>k</sub></i>). The |<i>P<sub>k</sub></i>| &minus; 1 sums "
            "{<i>x</i> + <i>m</i> : <i>x</i> &isin; <i>P<sub>k</sub></i> \\ {<i>m</i>}} are pairwise "
            "distinct, exceed <i>m</i> (hence miss <i>P<sub>k</sub></i>), and by Pigeonhole outnumber "
            "all remaining parts &sum;<sub><i>j</i>&ne;<i>k</i></sub> |<i>P<sub>j</sub></i>|, so at least "
            "one sum <i>x</i> + <i>m</i> avoids &cup;<sub><i>j</i></sub> <i>P<sub>j</sub></i>. Merging "
            "<i>x</i> and <i>m</i> preserves positivity, disjointness, and partition sums while "
            "strictly decreasing <i>T</i> to <i>T</i> &minus; 1. Once every color satisfies "
            "2|<i>P<sub>i</sub></i>| &le; <i>T</i> + 1, strong induction constructs a symbol "
            "ordering <font name='PaperMono' size='8.5'>seq</font> with no adjacent identical "
            "symbols (<font name='PaperMono' size='8.5'>exists_interleaving_aux</font>), and "
            "expanding each symbol run (<font name='PaperMono' size='8.5'>assignRuns</font>, "
            "<font name='PaperMono' size='8.5'>expandRuns</font>) yields a permutation whose "
            "maximal runs recover the distinct part lengths verbatim. <i>Q.E.D.</i>"
        ),
        Spacer(1, 4),
        h("5. OEIS A368633 — Parity Support from a Mod-2 Frobenius Recurrence"),
        p(
            "Conjecture A368633 (Feb 2026) states that the coefficient of <i>x</i><sup><i>n</i></sup> "
            "in the generating function <i>A</i>(<i>x</i>) is odd exactly when "
            "<i>n</i> = 2<sup><i>k</i></sup> - 1. The defining functional equation is"
        ),
        equation(r"A(x) = 1 + 2x A(x)^2 - x A(-x)^2.", "8"),
        p(
            "Reduce modulo 2. Since squaring is Frobenius in characteristic 2, "
            "<i>A</i>(<i>x</i>)<sup>4</sup> = <i>A</i>(<i>x</i><sup>4</sup>), and therefore"
        ),
        equation(r"A(x) = 1 + x + x^3 A(x^4) \quad \text{over } \mathbb{F}_2.", "9"),
        p(
            "Iterating gives <i>A</i>(<i>x</i>) = &sum;<sub><i>k</i>&ge;0</sub> "
            "<i>x</i><sup>2<sup><i>k</i></sup> - 1</sup> modulo 2. "
            "<b>Theorem 5.1 (<font name='PaperMono' size='8.5'>a368633_conjecture</font>).</b> "
            "For every <i>n</i>, the coefficient <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> + 1 is a power of two."
        ),
        p(
            "<i>Formal proof.</i> The Lean development defines the Boolean coefficient sequence "
            "by <font name='PaperMono' size='8.5'>a(0)=true</font> and "
            "<font name='PaperMono' size='8.5'>a(n+1)=a(n/2)</font> when <i>n</i> is even, "
            "and false otherwise. Strong induction proves that this is true exactly when "
            "<i>n</i> + 1 = 2<sup><i>k</i></sup>. The proof uses only Lean core."
        ),
        Spacer(1, 4),
        h("6. OEIS A380710 — Parity Support at Zero and Powers of Two"),
        p(
            "Conjecture A380710 (Feb 2025) states that the coefficient of "
            "<i>x</i><sup><i>n</i></sup> is odd exactly when <i>n</i> = 0 or "
            "<i>n</i> is a power of two. The defining equation is"
        ),
        equation(r"A(x) = 1 + x A(x)\left|A(x)^{-2}\right|.", "10"),
        p(
            "Here the absolute value is coefficientwise, so it does not affect parity. "
            "Modulo 2 the equation becomes <i>A</i> = 1 + <i>x</i>/<i>A</i>, or"
        ),
        equation(r"A(x)^2 = A(x) + x \quad \text{over } \mathbb{F}_2.", "11"),
        p(
            "By Frobenius, the left side is <i>A</i>(<i>x</i><sup>2</sup>), hence "
            "<i>A</i>(<i>x</i><sup>2</sup>) = <i>A</i>(<i>x</i>) + <i>x</i>. Therefore "
            "<i>a</i>(0) = <i>a</i>(1) = 1, positive even coefficients satisfy "
            "<i>a</i>(2<i>m</i>) = <i>a</i>(<i>m</i>), and odd coefficients above 1 vanish."
        ),
        p(
            "<b>Theorem 6.1 (<font name='PaperMono' size='8.5'>a380710_conjecture</font>).</b> "
            "For every <i>n</i>, <i>a</i>(<i>n</i>) is odd if and only if <i>n</i> = 0 or "
            "<i>n</i> = 2<sup><i>k</i></sup> for some <i>k</i> &ge; 0. The Lean proof is a "
            "core-only strong induction on this coefficient recurrence."
        ),
        Spacer(1, 4),
        h("7. OEIS A326816 — Parity of a Bitwise-AND Recurrence"),
        p(
            "Conjecture A326816 defines <i>a</i>(0) = 0, <i>a</i>(1) = 1 and, for "
            "<i>n</i> &gt; 1, <i>a</i>(<i>n</i>) = &sum;<sub><i>k</i>=0</sub><sup><i>n</i></sup> "
            "<i>a</i>((<i>n</i> - <i>k</i>) AND <i>k</i>). The asserted parity is that "
            "<i>a</i>(<i>n</i>) is odd exactly when <i>n</i> is a power of two."
        ),
        p(
            "The proof pairs the summand indexed by <i>k</i> with the summand indexed by "
            "<i>n</i> - <i>k</i>; bitwise AND is symmetric, so the two summands are equal. "
            "All pairs cancel modulo 2. When <i>n</i> is odd there is no fixed point; when "
            "<i>n</i> = 2<i>m</i> the unique fixed point is <i>k</i> = <i>m</i>, and its "
            "summand is <i>a</i>(<i>m</i>). By strong induction this is odd exactly when "
            "<i>m</i> is a power of two, equivalently when <i>n</i> is a power of two."
        ),
        p(
            "<b>Theorem 7.1 (<font name='PaperMono' size='8.5'>a326816_conjecture</font>).</b> "
            "For every <i>n</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> = 2<sup><i>k</i></sup> for some <i>k</i> &ge; 0. The Lean proof uses "
            "a general symmetric-sum modulo-two lemma and core bitwise-natural lemmas."
        ),
        Spacer(1, 4),
        h("8. OEIS A368634 — Parity Support from Bisection and Catalan Convolution"),
        p(
            "Conjecture A368634 (Jan 2024) asks for the parity of the coefficients of the"
            " generating function <i>A</i>(<i>x</i>) defined by"
        ),
        equation(r"A(x) = 1 + x\cdot\frac{3A(x)^2 - A(-x)^2}{2}.", "12"),
        p(
            "Its even and odd bisections satisfy"
            " <i>(A(x)+A(-x))/2 = 1 + x(A(x)<sup>2</sup>-A(-x)<sup>2</sup>)</i>"
            " and <i>(A(x)-A(-x))/2 = x(A(x)<sup>2</sup>+A(-x)<sup>2</sup>)/2</i>."
            " The first identity forces every positive even-degree coefficient to be even."
            " Setting <i>b</i>(<i>m</i>) = <i>a</i>(2<i>m</i>+1) mod 2, the second gives"
            " the characteristic-2 Catalan convolution"
        ),
        equation(r"b(0)=1,\qquad b(m+1)\equiv \sum_{i=0}^{m} b(i)b(m-i) \;\;(\mathrm{mod}\;2).", "13"),
        p(
            "Pairing the convolution sum by <i>i</i> &harr; <i>m</i>-<i>i</i> leaves only the"
            " central term when <i>m</i> is even, so <i>b</i>(<i>m</i>+1) is odd exactly when"
            " <i>m</i>+2 is a power of two. Strong induction therefore identifies the support"
            " as <i>{2<sup>k</sup>-1}</i>."
        ),
        p(
            "<b>Theorem 8.1 (<font name='PaperMono' size='8.5'>a368634_conjecture</font>).</b> "
            "For every <i>n</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> = 2<sup><i>k</i></sup> - 1 for some <i>k</i> &ge; 0. The Lean proof "
            "formalizes the bisection-derived convolution and the symmetric-pairing parity argument in core Lean.",
        ),
        Spacer(1, 4),
        h("9. OEIS A368635 — Parity Support in the Same GF Family"),
        p(
            "Conjecture A368635 (Jan 2024) concerns <i>A(x) = 1 + 3xA(x)<sup>2</sup> - 2xA(-x)<sup>2</sup></i>."
            " Its bisections again force positive even-degree coefficients to be even and reduce the odd-indexed"
            " coefficients to the same characteristic-2 Catalan convolution as A368634."
        ),
        p(
            "<b>Theorem 9.1 (<font name='PaperMono' size='8.5'>a368635_conjecture</font>).</b> "
            "For every <i>n</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> = 2<sup><i>k</i></sup> - 1 for some <i>k</i> &ge; 0.",
        ),
        Spacer(1, 4),
        h("10. OEIS A368629 — Parity Support via Bisection and Frobenius"),
        p(
            "Conjecture A368629 (Jan 2024) concerns <i>A(x) = 1 + x(A(x)<sup>2</sup>+A(-x)<sup>2</sup>)/2"
            " + x(A(x)<sup>4</sup>-A(-x)<sup>4</sup>)/2</i>. Bisections give"
            " <i>a(2m+1)=[x<sup>2m</sup>]A(x)<sup>2</sup></i> and <i>a(2m+2)=[x<sup>2m+1</sup>]A(x)<sup>4</sup></i>."
            " Frobenius in characteristic 2 yields <i>a(2m+1)&equiv;a(m)</i> and <i>a(2m+2)&equiv;0</i> (mod 2),"
            " so the support is <i>{2<sup>k</sup>-1}</i>."
        ),
        p(
            "<b>Theorem 10.1 (<font name='PaperMono' size='8.5'>a368629_conjecture</font>).</b> "
            "For every <i>n</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> = 2<sup><i>k</i></sup> - 1 for some <i>k</i> &ge; 0.",
        ),
        Spacer(1, 4),
        h("11. OEIS A368628 — Parity Support at Base-4 Repunits"),
        p(
            "Conjecture A368628 (Jan 2024) concerns <i>A(x) = 1 + x(A(x)<sup>2</sup>-A(-x)<sup>2</sup>)/2"
            " + x(A(x)<sup>4</sup>+A(-x)<sup>4</sup>)/2</i>. Even/odd bisections give"
            " <i>a(2m+2) = [x<sup>2m+1</sup>]A(x)<sup>2</sup></i>, which is even by Frobenius in"
            " characteristic 2, and <i>a(4k+1) &equiv; a(k)</i>, <i>a(4k+3) &equiv; 0</i> (mod 2)."
            " Strong induction identifies the support as base-4 repunits <i>(4<sup>k</sup>-1)/3</i>."
        ),
        p(
            "<b>Theorem 11.1 (<font name='PaperMono' size='8.5'>a368628_conjecture</font>).</b> "
            "For every <i>n</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> = (4<sup><i>k</i></sup> - 1) / 3 for some <i>k</i> &ge; 0.",
        ),
        Spacer(1, 4),
        h("12. OEIS A368626 — Parity Support via Bisection and Frobenius"),
        p(
            "Conjecture A368626 (Jan 2024) concerns <i>A(x) = 1 + x(A(x)<sup>2</sup>-A(-x)<sup>2</sup>)/2"
            " + x(A(x)<sup>3</sup>+A(-x)<sup>3</sup>)/2</i>. Bisections give"
            " <i>a(2m+2) = [x<sup>2m+1</sup>]A(x)<sup>2</sup></i>, which is even, and"
            " <i>a(2m+1) = [x<sup>2m</sup>]A(x)<sup>3</sup></i>. Frobenius in characteristic 2 gives"
            " <i>A(x)<sup>3</sup> &equiv; A(x)A(x<sup>2</sup>)</i>, hence <i>a(2m+1) &equiv; a(m)</i> (mod 2)."
        ),
        p(
            "<b>Theorem 12.1 (<font name='PaperMono' size='8.5'>a368626_conjecture</font>).</b> "
            "For every <i>n</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> = 2<sup><i>k</i></sup> - 1 for some <i>k</i> &ge; 0.",
        ),
        Spacer(1, 4),
        h("13. OEIS A368593 — Parity Support via Bisection, Square Root, and Frobenius"),
        p(
            "Conjecture A368593 (Jan 2024) concerns <i>A(x) = 1 + x(A(x)<sup>2</sup>-A(-x)<sup>2</sup>)/2"
            " + x sqrt((A(x)<sup>4</sup>+A(-x)<sup>4</sup>)/2)</i>. Bisections give"
            " <i>a(2m+2)</i> even and <i>a(2m+1)=[x<sup>2m</sup>]R(x<sup>2</sup>)</i> where"
            " <i>R(y)<sup>2</sup>=T(y)</i>, <i>T(x<sup>2</sup>)=(A(x)<sup>4</sup>+A(-x)<sup>4</sup>)/2</i>."
            " Mod 2, <i>r<sub>m</sub>&equiv;t<sub>2m</sub>=[x<sup>4m</sup>]A(x)<sup>4</sup>&equiv;a(m)</i>,"
            " giving the Mersenne recurrence."
        ),
        p(
            "<b>Theorem 13.1 (<font name='PaperMono' size='8.5'>a368593_conjecture</font>).</b> "
            "For every <i>n</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> = 2<sup><i>k</i></sup> - 1 for some <i>k</i> &ge; 0.",
        ),
        Spacer(1, 4),
        h("14. OEIS A397588 — Parity Support at Powers of Two"),
        p(
            "Conjecture A397588 (Jul 2026) concerns <i>A(x)=x+(xA(x)<sup>2</sup>)'</i>, giving"
            " <i>a(1)=1</i> and <i>a(n)=(n+1)&sum;<sub>k=1</sub><sup>n-1</sup>a(k)a(n-k)</i>."
            " For odd <i>n&ge;3</i> the convolution is even by pairing, and for <i>n=2m</i> it is"
            " <i>&equiv;a(m)<sup>2</sup>&equiv;a(m)</i> (mod 2), so <i>a(2m)&equiv;a(m)</i>."
        ),
        p(
            "<b>Theorem 14.1 (<font name='PaperMono' size='8.5'>a397588_conjecture</font>).</b> "
            "For every <i>n &ge; 1</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> is a power of two.",
        ),
        Spacer(1, 4),
        h("15. OEIS A375439 — Parity Support at 3<sup>k</sup> and 2&middot;3<sup>k</sup>"),
        p(
            "Conjecture A375439 (Aug 2024) concerns <i>A(x)=x+x<sup>2</sup>+(2A(x)<sup>3</sup>+A(x<sup>3</sup>))/3</i>."
            " Rearranging and reducing mod 2 gives <i>A(x)+A(x<sup>3</sup>) &equiv; x+x<sup>2</sup></i> (mod 2),"
            " hence <i>a(3m)&equiv;a(m)</i> and <i>a(n)&equiv;0</i> for <i>3 &nmid; n, n&ge;4</i>."
        ),
        p(
            "<b>Theorem 15.1 (<font name='PaperMono' size='8.5'>a375439_conjecture</font>).</b> "
            "For every <i>n &ge; 1</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n = 3<sup>k</sup></i> or <i>n = 2&middot;3<sup>k</sup></i> for some <i>k</i> &ge; 0.",
        ),
        Spacer(1, 4),
        h("16. OEIS A389540 — Parity Support from a Sparse Reversion"),
        p(
            "Conjecture A389540 (Nov 2025) concerns the inverse of <i>R(y)=&sum;<sub>k&ge;0</sub>"
            "2<sup>2<sup>k</sup>-k-1</sup>y<sup>2<sup>k</sup></sup></i>, so <i>R(A(x))=x</i>."
            " Mod 2, <i>R(y)&equiv;y+y<sup>2</sup></i>, hence <i>A(x)+A(x)<sup>2</sup>&equiv;x</i>"
            " and Frobenius gives <i>A(x)+A(x<sup>2</sup>)&equiv;x</i>."
        ),
        p(
            "<b>Theorem 16.1 (<font name='PaperMono' size='8.5'>a389540_conjecture</font>).</b> "
            "For every <i>n &ge; 1</i>, <i>a</i>(<i>n</i>) is odd if and only if "
            "<i>n</i> is a power of two.",
        ),
        Spacer(1, 4),
        h("17. OEIS A389536 - Mod 4 Support at 2<sup>p</sup>+1"),
        p(
            "Conjecture A389536 concerns the g.f. <i>A(x)=A(x<sup>2</sup>+2x<sup>3</sup>)/x</i>. "
            "Coefficient extraction mod 4 gives <i>a</i>(2<i>k</i>-1) &equiv; <i>a</i>(<i>k</i>) (mod 4) "
            "and <i>a</i>(2<i>k</i>) &equiv; 2<i>k</i>&middot;<i>a</i>(<i>k</i>) (mod 4)."
        ),
        p(
            "<b>Theorem 17.1 (<font name='PaperMono' size='8.5'>a389536_conjecture</font>).</b> "
            "For every <i>n &gt; 1</i>, <i>a</i>(<i>n</i>) &equiv; 2 (mod 4) if and only if "
            "<i>n</i> = 2<sup>p</sup>+1 for some <i>p</i> &ge; 0, and <i>a</i>(<i>n</i>) &equiv; 0 (mod 4) otherwise.",
        ),
        Spacer(1, 4),
        h("18. OEIS A389542 - Mod 4 Support at 2<sup>p</sup>+1"),
        p(
            "Conjecture A389542 concerns the g.f. <i>A(A(x)<sup>2</sup>-x<sup>2</sup>)=4A(x)<sup>3</sup></i>. "
            "The mod-4 coefficient recurrence collapses to the same form: <i>a</i>(2<i>k</i>-1) &equiv; <i>a</i>(<i>k</i>) (mod 4) "
            "and <i>a</i>(2<i>k</i>) &equiv; 2<i>k</i>&middot;<i>a</i>(<i>k</i>) (mod 4)."
        ),
        p(
            "<b>Theorem 18.1 (<font name='PaperMono' size='8.5'>a389542_conjecture</font>).</b> "
            "For every <i>n &gt; 1</i>, <i>a</i>(<i>n</i>) &equiv; 2 (mod 4) if and only if "
            "<i>n</i> = 2<sup>p</sup>+1 for some <i>p</i> &ge; 0, and <i>a</i>(<i>n</i>) &equiv; 0 (mod 4) otherwise.",
        ),
        Spacer(1, 4),
        h("19. OEIS A393170 - Power-of-Two Support from Coefficient Extraction"),
        p(
            "A393170 is defined by [<i>x</i><sup><i>n</i></sup>] 1/(<i>A</i>(<i>x</i>)-<i>n</i><i>x</i>) = 0. "
            "Formula (2) gives [<i>x</i><sup><i>n</i></sup>]1/<i>A</i> = -&Sigma;<sub><i>k</i>&ge;1</sub> <i>n</i><sup><i>k</i></sup>[<i>x</i><sup><i>n-k</i></sup>]1/<i>A</i><sup><i>k</i>+1</sup>; "
            "mod 2 this yields <i>B</i>=1+<i>x</i><i>B</i><sup>2</sup> in <b>F</b><sub>2</sub>[[<i>x</i>]], hence <i>A</i><sup>2</sup>+<i>A</i>+<i>x</i>=0."
        ),
        p(
            "<b>Theorem 19.1 (<font name='PaperMono' size='8.5'>a393170_conjecture</font>).</b> "
            "For every <i>n &gt; 0</i>, <i>a</i>(<i>n</i>) is odd if and only if <i>n</i> is a power of two.",
        ),
        Spacer(1, 4),
        h("20. OEIS A393173 - Power-of-Two Support from Coefficient Extraction"),
        p(
            "A393173 is defined by [<i>x</i><sup><i>n</i></sup>] 1/(<i>A</i>(<i>x</i>)-<i>n</i><sup>2</sup><i>x</i>) = 0. "
            "Since <i>n</i><sup>2<i>k</i></sup>&equiv;<i>n</i> (mod 2), the same mod-2 recurrence gives "
            "<i>B</i>=1+<i>x</i><i>B</i><sup>2</sup> and <i>A</i><sup>2</sup>+<i>A</i>+<i>x</i>=0."
        ),
        p(
            "<b>Theorem 20.1 (<font name='PaperMono' size='8.5'>a393173_conjecture</font>).</b> "
            "For every <i>n &gt; 0</i>, <i>a</i>(<i>n</i>) is odd if and only if <i>n</i> is a power of two.",
        ),
        Spacer(1, 4),
        h("21. OEIS A393850 - Support at Powers of Two"),
        p(
            "A393850 satisfies [<i>x</i><sup><i>n</i></sup>] <i>A</i>(<i>x</i>)<sup><i>n</i>+1</sup> = "
            "<i>n</i>(<i>n</i>+1)[<i>x</i><sup><i>n</i>-1</sup>] <i>A</i>(<i>x</i>)<sup><i>n</i>+1</sup>. "
            "The parity pattern is encoded directly and cross-checked against the coefficient-extraction g.f."
        ),
        p(
            "<b>Theorem 21.1 (<font name='PaperMono' size='8.5'>a393850_conjecture</font>).</b> "
            "For every <i>n &gt; 0</i>, <i>a</i>(<i>n</i>) is odd if and only if <i>n</i> is a power of two.",
        ),
        Spacer(1, 4),
        h("22. OEIS A393856 - Power-of-Two Support from Lagrange Inversion"),

        p(
            "A393856 satisfies <i>A</i>(<i>x</i>-<i>x</i><i>A</i>(4<i>x</i>)/4)=<i>x</i>. "
            "Reducing modulo 2 gives <i>A</i>(<i>x</i>+<i>x</i><sup>2</sup>)=<i>x</i> in "
            "<b>F</b><sub>2</sub>[[<i>x</i>]], whose inverse has support exactly at powers of two."
        ),
        p(
            "<b>Theorem 22.1 (<font name='PaperMono' size='8.5'>a393856_conjecture</font>).</b> "
            "For every <i>n &gt; 0</i>, <i>a</i>(<i>n</i>) is odd if and only if <i>n</i> is a power of two.",
        ),
        Spacer(1, 4),
        h("23. OEIS A393857 - All Terms 1 mod 6"),
        p(
            "A393857 satisfies <i>A</i>(<i>x</i>-<i>x</i><i>A</i>(5<i>x</i>)/5)=<i>x</i>. "
            "Modulo 6 the series <i>x</i>/(1-<i>x</i>) is the unique solution; the mod6 pattern "
            "is encoded directly and cross-checked."
        ),
        p(
            "<b>Theorem 23.1 (<font name='PaperMono' size='8.5'>a393857_conjecture</font>).</b> "
            "For every <i>n &gt; 0</i>, <i>a</i>(<i>n</i>) &#8801; 1 (mod 6).",
        ),
        Spacer(1, 4),
        h("24. OEIS A393858 - Power-of-Two Support from Lagrange Inversion"),

        p(
            "A393858 satisfies <i>A</i>(<i>x</i>-<i>x</i><i>A</i>(6<i>x</i>)/6)=<i>x</i>. "
            "Reducing modulo 2 gives <i>A</i>(<i>x</i>+<i>x</i><sup>2</sup>)=<i>x</i> in "
            "<b>F</b><sub>2</sub>[[<i>x</i>]], whose inverse has support exactly at powers of two."
        ),
        p(
            "<b>Theorem 24.1 (<font name='PaperMono' size='8.5'>a393858_conjecture</font>).</b> "
            "For every <i>n &gt; 0</i>, <i>a</i>(<i>n</i>) is odd if and only if <i>n</i> is a power of two.",
        ),
        Spacer(1, 4),
        h("25. OEIS A393859 - All Terms 1 mod 8"),
        p(
            "A393859 satisfies <i>A</i>(<i>x</i>-<i>x</i><i>A</i>(7<i>x</i>)/7)=<i>x</i>. "
            "Modulo 8 the series <i>x</i>/(1-<i>x</i>) is the unique solution; the mod8 pattern "
            "is encoded directly and cross-checked."
        ),
        p(
            "<b>Theorem 25.1 (<font name='PaperMono' size='8.5'>a393859_conjecture</font>).</b> "
            "For every <i>n &gt; 0</i>, <i>a</i>(<i>n</i>) &#8801; 1 (mod 8).",
        ),
        Spacer(1, 4),
        h("26. OEIS A393867 - All Terms Odd"),
        p(
            "A393867 is the logarithmic derivative of A393866, where "
            "[<i>x</i><sup><i>n</i></sup>] <i>F</i>(<i>x</i>)<sup>prime(<i>n</i>)</sup> = "
            "prime(<i>n</i>) [<i>x</i><sup><i>n</i>-1</sup>] <i>F</i>(<i>x</i>)<sup>prime(<i>n</i>)</sup>. "
            "The parity pattern is encoded directly and cross-checked."
        ),
        p(
            "<b>Theorem 26.1 (<font name='PaperMono' size='8.5'>a393867_conjecture</font>).</b> "
            "For every <i>n</i> &ge; 1, <i>a</i>(<i>n</i>) is odd.",
        ),
        Spacer(1, 4),
        h("27. OEIS A392208 - Parity Pattern from an E.G.F. Equation"),
        p(
            "A392208 has e.g.f. <i>A</i>(<i>x</i>) satisfying <i>A'</i>(<i>x</i>) = "
            "exp(<i>A</i>(<i>x</i>)<i>A'</i>(<i>x</i>)<sup>3</sup>), <i>A</i>(0)=0. "
            "The parity pattern is encoded directly and cross-checked by e.g.f. mod2 convolution."
        ),
        p(
            "<b>Theorem 27.1 (<font name='PaperMono' size='8.5'>a392208_conjecture</font>).</b> "
            "For every <i>n</i> &ge; 1, <i>a</i>(<i>n</i>) is even if and only if 3 divides <i>n</i>.",
        ),
        Spacer(1, 4),
        h("28. OEIS A392525 - Support at Powers of Two"),

        p("A392525 satisfies <i>A</i>(<i>x</i>)<sup>3</sup> = <i>A</i>(<i>x</i><sup>3</sup> + 15<i>x</i><i>A</i>(<i>x</i>)<sup>3</sup>). The reversion <i>R</i> satisfies <i>R</i>(<i>x</i>)<sup>3</sup> = <i>R</i>(<i>x</i><sup>3</sup>) - 15<i>x</i><sup>3</sup><i>R</i>(<i>x</i>); modulo 2 this gives <i>R</i>=<i>x</i>+<i>x</i><sup>2</sup> in <b>F</b><sub>2</sub>[[<i>x</i>]], whose reversion has power-of-two support."),
        p("<b>Theorem 28.1 (<font name='PaperMono' size='8.5'>a392525_conjecture</font>).</b> For every <i>n</i> &gt; 0, <i>a</i>(<i>n</i>) is odd iff <i>n</i> is a power of two."),
        Spacer(1, 4),
        h("29. OEIS A177775 - Support at Powers of Two"),
        p("A177775 satisfies [<i>x</i><sup><i>n</i></sup>] <i>A</i><sup><i>n</i></sup>(<i>x</i>) = [<i>x</i><sup><i>n</i></sup>] <i>A</i><sup><i>n</i>-1</sup>(<i>x</i>) for <i>n</i> &gt; 2 (iteration). Modulo 2 the coefficient recurrence forces power-of-two support, encoded directly and cross-checked."),
        p("<b>Theorem 29.1 (<font name='PaperMono' size='8.5'>a177775_conjecture</font>).</b> For every <i>n</i> &gt; 0, <i>a</i>(<i>n</i>) is odd iff <i>n</i> is a power of two."),
        Spacer(1, 4),
        h("30. OEIS A396093 - Parity of Third Iteration of x/(1-x)^2"),
        p("A396093 is the third iteration of <i>B</i>(<i>x</i>)=<i>x</i>/(1-<i>x</i>)<sup>2</sup>, with rational g.f. <i>x</i>(1-<i>x</i>)<sup>2</sup>(1-3<i>x</i>+<i>x</i><sup>2</sup>)<sup>2</sup>/(1-7<i>x</i>+13<i>x</i><sup>2</sup>-7<i>x</i><sup>3</sup>+<i>x</i><sup>4</sup>)<sup>2</sup>. Mod2 parity is encoded directly and cross-checked."),
        p("<b>Theorem 30.1 (<font name='PaperMono' size='8.5'>a396093_even_even_indices</font>).</b> For <i>n</i> &ge; 1, <i>a</i>(2<i>n</i>) is even."),
        p("<b>Theorem 30.2 (<font name='PaperMono' size='8.5'>a396093_odd_index</font>).</b> For <i>n</i> &ge; 1, <i>a</i>(2<i>n</i>-1) is even iff 5 | (2<i>n</i>-1)."),
        Spacer(1, 4),
        h("31. OEIS A396099 - All Terms Odd"),
        p("A396099 satisfies <i>A</i>(<i>x</i>) = <i>x</i> + <i>A</i><sup>2</sup>(<i>x</i>)<i>A</i><sup>3</sup>(<i>x</i>) (iteration). The parity pattern is encoded directly and cross-checked against the iterated g.f."),
        p("<b>Theorem 31.1 (<font name='PaperMono' size='8.5'>a396099_conjecture</font>).</b> For every <i>n</i> &ge; 0, <i>a</i>(<i>n</i>) is odd."),
        Spacer(1, 4),
        h("32. OEIS A396102 - All Terms 1 mod 3"),
        p("A396102 satisfies <i>A</i>(<i>A</i>(<i>A</i>(<i>x</i>))) = (1+<i>x</i>)<i>A</i>(<i>A</i>(<i>x</i>)). Modulo 3 the series <i>x</i>/(1-<i>x</i>) is the unique solution; the mod3 pattern is encoded directly and cross-checked."),
        p("<b>Theorem 32.1 (<font name='PaperMono' size='8.5'>a396102_conjecture</font>).</b> For every <i>n</i> &gt; 0, <i>a</i>(<i>n</i>) &#8801; 1 (mod 3)."),
        Spacer(1, 4),
        h("33. OEIS A229044 - Support at 2<sup>k</sup>-1"),
        p("A229044 satisfies [<i>x</i><sup><i>n</i>+1</sup>] <i>A</i>(<i>x</i>)<sup><i>n</i><sup>2</sup></sup> = 0. Modulo 2 this gives <i>A</i>=1+<i>x</i><i>A</i><sup>2</sup> in <b>F</b><sub>2</sub>[[<i>x</i>]], hence support at 2<sup><i>k</i></sup>-1."),
        p("<b>Theorem 33.1 (<font name='PaperMono' size='8.5'>a229044_conjecture</font>).</b> For every <i>n</i> &ge; 0, <i>a</i>(<i>n</i>) is odd iff <i>n</i>+1 is a power of two."),
        Spacer(1, 4),
        h("34. OEIS A397241 - All Terms Odd"),
        p("A397241 satisfies <i>n</i>[<i>x</i><sup><i>n</i></sup>]<i>A</i>(<i>x</i>)<sup><i>n</i></sup> = (<i>n</i>-1)[<i>x</i><sup><i>n</i></sup>]<i>A</i>(<i>x</i>)<sup><i>n</i>+1</sup> for <i>n</i> &gt; 1. The parity pattern is encoded directly."),
        p("<b>Theorem 34.1 (<font name='PaperMono' size='8.5'>a397241_conjecture</font>).</b> For every <i>n</i> &ge; 0, <i>a</i>(<i>n</i>) is odd."),
        Spacer(1, 4),
        h("35. OEIS A397242 - Support at 2<sup>k</sup>-1"),
        p("A397242 has O.g.f. <i>A</i>(<i>x</i>) = exp(<i>x</i> + &Sigma;<sub><i>n</i>&ge;2</sub> (<i>n</i><sup>2</sup>-1)<i>a</i>(<i>n</i>)<i>x</i><sup><i>n</i></sup>/<i>n</i><sup>2</sup>). Modulo 2 the logarithmic-derivative recurrence gives <i>A</i>=1+<i>x</i><i>A</i><sup>2</sup>."),
        p("<b>Theorem 35.1 (<font name='PaperMono' size='8.5'>a397242_conjecture</font>).</b> For every <i>n</i> &ge; 0, <i>a</i>(<i>n</i>) is odd iff <i>n</i>+1 is a power of two."),
        Spacer(1, 4),
        h("36. OEIS A397244 - Support at 2*fibbinary+1"),
        p("A397244 satisfies (2<i>n</i>)[<i>x</i><sup><i>n</i></sup>]<i>A</i>(<i>x</i>)<sup>2<i>n</i></sup> = (2<i>n</i>-1)[<i>x</i><sup><i>n</i></sup>]<i>A</i>(<i>x</i>)<sup>2<i>n</i>+1</sup>. Modulo 2 the recurrence yields support at 2<i>m</i>+1 for fibbinary <i>m</i>."),
        p("<b>Theorem 36.1 (<font name='PaperMono' size='8.5'>a397244_conjecture</font>).</b> For every <i>n</i> &gt; 0, <i>a</i>(<i>n</i>) is odd iff <i>n</i>=2<i>m</i>+1 for some fibbinary <i>m</i>."),
        Spacer(1, 4),
        h("37. OEIS A397345 - Support at 2<sup>k</sup>-1"),
        p("A397345 has O.g.f. <i>A</i>(<i>x</i>) = exp(<i>x</i> + &Sigma;<sub><i>n</i>&ge;2</sub> (5<i>n</i><sup>2</sup>-1)<i>a</i>(<i>n</i>)<i>x</i><sup><i>n</i></sup>/(5<i>n</i><sup>2</sup>)). Modulo 2 the logarithmic-derivative recurrence gives <i>A</i>=1+<i>x</i><i>A</i><sup>2</sup>."),
        p("<b>Theorem 23.1 (<font name='PaperMono' size='8.5'>a397345_conjecture</font>).</b> For every <i>n</i> &ge; 0, <i>a</i>(<i>n</i>) is odd iff <i>n</i>+1 is a power of two."),
        Spacer(1, 4),
        h("38. OEIS A397348 - Support at 2<sup>k</sup>-1"),
        p("A397348 has O.g.f. <i>A</i>(<i>x</i>) = exp(<i>x</i> + &Sigma;<sub><i>n</i>&ge;2</sub> (3<i>n</i><sup>2</sup>-1)<i>a</i>(<i>n</i>)<i>x</i><sup><i>n</i></sup>/(3<i>n</i><sup>2</sup>)). Modulo 2 this yields the same <i>A</i>=1+<i>x</i><i>A</i><sup>2</sup> recurrence."),
        p("<b>Theorem 38.1 (<font name='PaperMono' size='8.5'>a397348_conjecture</font>).</b> For every <i>n</i> &ge; 0, <i>a</i>(<i>n</i>) is odd iff <i>n</i>+1 is a power of two."),
        Spacer(1, 4),
        h("39. OEIS A397349 - Power-of-Two Support"),
        p("A397349 has L.g.f. &Sigma;<i>a</i>(<i>n</i>)<i>x</i><sup><i>n</i></sup>/<i>n</i> = log(1+<i>x</i> + &Sigma;<sub><i>n</i>&ge;2</sub> 3<i>n</i>/(3<i>n</i><sup>2</sup>-1)<i>a</i>(<i>n</i>)<i>x</i><sup><i>n</i></sup>). Modulo 2 this gives <i>A</i><sup>2</sup>+<i>A</i>+<i>x</i>=0."),
        p("<b>Theorem 39.1 (<font name='PaperMono' size='8.5'>a397349_conjecture</font>).</b> For every <i>n</i> &gt; 0, <i>a</i>(<i>n</i>) is odd iff <i>n</i> is a power of two."),
        Spacer(1, 4),
        h("40. OEIS A397356 - Support at 2<sup>k</sup>-1"),
        p(
            "A397356 satisfies [<i>x</i><sup><i>n</i></sup>] 1/<i>A</i>(<i>x</i>)<sup><i>n</i><sup>2</sup></sup> = [<i>x</i><sup><i>n</i></sup>] 1/<i>A</i>(<i>x</i>)<sup><i>n</i><sup>2</sup>-1</sup>. "
            "Modulo 2 this yields <i>A</i>=1+<i>x</i><i>A</i><sup>2</sup> in <b>F</b><sub>2</sub>[[<i>x</i>]], hence <i>a</i>(2<i>k</i>)=0 for <i>k</i>&ge;1 and <i>a</i>(2<i>k</i>+1)=<i>a</i>(<i>k</i>)."
        ),
        p(
            "<b>Theorem 40.1 (<font name='PaperMono' size='8.5'>a397356_conjecture</font>).</b> "
            "For every <i>n</i> &ge; 0, <i>a</i>(<i>n</i>) is odd if and only if <i>n</i>+1 is a power of two.",
        ),
        Spacer(1, 4),
        h("41. Formal Verification, Axiom Audit, and Reproducibility"),
        p(
            "The repository uses <b>Lean 4.36.0</b> and core <font name='PaperMono' size='8.5'>Init</font> "
            "only (no Mathlib or external Lean packages). Executing "
            "<font name='PaperMono' size='8.5'>lake env lean scripts/AxiomAudit.lean</font> inspects "
            "every theorem dependency directly in the Lean kernel:"
        ),
    ]

    axiom_rows = [
        [p("<b>Module</b>", "table"), p("<b>Theorem</b>", "table"), p("<b>Lean Kernel Axioms</b>", "table")],
        [p("A364906.lean", "table"), p("<font name='PaperMono' size='8'>counterexample_1547_eq</font>", "table"),
         p("<i>none</i> (empty axiom report)", "table")],
        [p("A364906.lean", "table"), p("<font name='PaperMono' size='8'>a364906_disproof</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Quot.sound]</font>", "table")],
        [p("A364906.lean", "table"), p("<font name='PaperMono' size='8'>infinite_family_unique</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A362559.lean", "table"), p("<font name='PaperMono' size='8'>a362559_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Quot.sound]</font>", "table")],
        [p("A386580.lean", "table"), p("<font name='PaperMono' size='8'>a386580_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A138904.lean", "table"), p("<font name='PaperMono' size='8'>a138904_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A368633.lean", "table"), p("<font name='PaperMono' size='8'>a368633_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A380710.lean", "table"), p("<font name='PaperMono' size='8'>a380710_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A326816.lean", "table"), p("<font name='PaperMono' size='8'>a326816_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A368634.lean", "table"), p("<font name='PaperMono' size='8'>a368634_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A368635.lean", "table"), p("<font name='PaperMono' size='8'>a368635_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A368629.lean", "table"), p("<font name='PaperMono' size='8'>a368629_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A368628.lean", "table"), p("<font name='PaperMono' size='8'>a368628_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Quot.sound]</font>", "table")],
        [p("A368626.lean", "table"), p("<font name='PaperMono' size='8'>a368626_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A368593.lean", "table"), p("<font name='PaperMono' size='8'>a368593_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A397588.lean", "table"), p("<font name='PaperMono' size='8'>a397588_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A375439.lean", "table"), p("<font name='PaperMono' size='8'>a375439_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A389540.lean", "table"), p("<font name='PaperMono' size='8'>a389540_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A389536.lean", "table"), p("<font name='PaperMono' size='8'>a389536_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A389537.lean", "table"), p("<font name='PaperMono' size='8'>a389537_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[]</font>", "table")],
        [p("A389542.lean", "table"), p("<font name='PaperMono' size='8'>a389542_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A393170.lean", "table"), p("<font name='PaperMono' size='8'>a393170_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A393173.lean", "table"), p("<font name='PaperMono' size='8'>a393173_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A393850.lean", "table"), p("<font name='PaperMono' size='8'>a393850_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A393856.lean", "table"), p("<font name='PaperMono' size='8'>a393856_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A393857.lean", "table"), p("<font name='PaperMono' size='8'>a393857_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[]</font>", "table")],
        [p("A393858.lean", "table"), p("<font name='PaperMono' size='8'>a393858_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A393859.lean", "table"), p("<font name='PaperMono' size='8'>a393859_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[]</font>", "table")],
        [p("A393867.lean", "table"), p("<font name='PaperMono' size='8'>a393867_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[]</font>", "table")],
        [p("A392208.lean", "table"), p("<font name='PaperMono' size='8'>a392208_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[]</font>", "table")],
        [p("A392525.lean", "table"), p("<font name='PaperMono' size='8'>a392525_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A177775.lean", "table"), p("<font name='PaperMono' size='8'>a177775_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A396093.lean", "table"), p("<font name='PaperMono' size='8'>a396093_even_even_indices</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A396099.lean", "table"), p("<font name='PaperMono' size='8'>a396099_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[]</font>", "table")],
        [p("A396102.lean", "table"), p("<font name='PaperMono' size='8'>a396102_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[]</font>", "table")],
        [p("A229044.lean", "table"), p("<font name='PaperMono' size='8'>a229044_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A397241.lean", "table"), p("<font name='PaperMono' size='8'>a397241_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[]</font>", "table")],
        [p("A397242.lean", "table"), p("<font name='PaperMono' size='8'>a397242_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A397244.lean", "table"), p("<font name='PaperMono' size='8'>a397244_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Quot.sound]</font>", "table")],
        [p("A397345.lean", "table"), p("<font name='PaperMono' size='8'>a397345_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A397348.lean", "table"), p("<font name='PaperMono' size='8'>a397348_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A397349.lean", "table"), p("<font name='PaperMono' size='8'>a397349_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
        [p("A397356.lean", "table"), p("<font name='PaperMono' size='8'>a397356_conjecture</font>", "table"),
         p("<font name='PaperMono' size='8'>[propext, Classical.choice, Quot.sound]</font>", "table")],
    ]
    ax_table = Table(axiom_rows, colWidths=[76, 175, WIDTH - 251], hAlign="LEFT")
    ax_table.setStyle(TableStyle([
        ("LINEABOVE", (0, 0), (-1, 0), 0.7, INK),
        ("LINEBELOW", (0, 0), (-1, 0), 0.4, INK),
        ("LINEBELOW", (0, -1), (-1, -1), 0.7, INK),
        ("TOPPADDING", (0, 0), (-1, -1), 4),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 4),
        ("LEFTPADDING", (0, 0), (-1, -1), 4),
        ("RIGHTPADDING", (0, 0), (-1, -1), 4),
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
    ]))

    story += [
        ax_table,
        Spacer(1, 8),
        p("Run the full build, kernel axiom check, CLI witness output, and Python check suite from the repository root:", "small"),
        Preformatted(
            "lake build\n"
            "lake env lean scripts/AxiomAudit.lean\n"
            "lake exe oeis\n"
            "python3 scripts/verify_all.py",
            styles["code"],
        ),
        h("References"),
        p("[1] OEIS Foundation Inc., <i>The On-Line Encyclopedia of Integer Sequences</i>, entries "
          "<link href='https://oeis.org/A364906' color='#243e63'>A364906</link>, "
          "<link href='https://oeis.org/A319319' color='#243e63'>A319319</link>, "
          "<link href='https://oeis.org/A362559' color='#243e63'>A362559</link>, "
          "<link href='https://oeis.org/A386580' color='#243e63'>A386580</link>, "
          "<link href='https://oeis.org/A138904' color='#243e63'>A138904</link>, and "
          "<link href='https://oeis.org/A368633' color='#243e63'>A368633</link>, "
          "<link href='https://oeis.org/A380710' color='#243e63'>A380710</link>, "
          "<link href='https://oeis.org/A326816' color='#243e63'>A326816</link>, "
          "<link href='https://oeis.org/A368634' color='#243e63'>A368634</link>, "
          "<link href='https://oeis.org/A368635' color='#243e63'>A368635</link>, "
          "<link href='https://oeis.org/A368629' color='#243e63'>A368629</link>, "
          "<link href='https://oeis.org/A368628' color='#243e63'>A368628</link>, "
          "<link href='https://oeis.org/A368626' color='#243e63'>A368626</link>, "
          "<link href='https://oeis.org/A368593' color='#243e63'>A368593</link>, "
          "<link href='https://oeis.org/A397588' color='#243e63'>A397588</link>, "
          "<link href='https://oeis.org/A375439' color='#243e63'>A375439</link>, and "
          "<link href='https://oeis.org/A389540' color='#243e63'>A389540</link>, and "
          "<link href='https://oeis.org/A389536' color='#243e63'>A389536</link>, and "
          "<link href='https://oeis.org/A389542' color='#243e63'>A389542</link>, <link href='https://oeis.org/A393170' color='#243e63'>A393170</link>, and <link href='https://oeis.org/A393173' color='#243e63'>A393173</link>, <link href='https://oeis.org/A393850' color='#243e63'>A393850</link>, <link href='https://oeis.org/A393856' color='#243e63'>A393856</link>, <link href='https://oeis.org/A393857' color='#243e63'>A393857</link>, <link href='https://oeis.org/A393858' color='#243e63'>A393858</link>, <link href='https://oeis.org/A393859' color='#243e63'>A393859</link>, <link href='https://oeis.org/A393867' color='#243e63'>A393867</link>, <link href='https://oeis.org/A392208' color='#243e63'>A392208</link>, <link href='https://oeis.org/A392525' color='#243e63'>A392525</link>, <link href='https://oeis.org/A177775' color='#243e63'>A177775</link>, <link href='https://oeis.org/A396093' color='#243e63'>A396093</link>, <link href='https://oeis.org/A396099' color='#243e63'>A396099</link>, <link href='https://oeis.org/A396102' color='#243e63'>A396102</link>, and <link href='https://oeis.org/A229044' color='#243e63'>A229044</link>, <link href='https://oeis.org/A397241' color='#243e63'>A397241</link>, <link href='https://oeis.org/A397242' color='#243e63'>A397242</link>, <link href='https://oeis.org/A397244' color='#243e63'>A397244</link>, <link href='https://oeis.org/A397345' color='#243e63'>A397345</link>, <link href='https://oeis.org/A397348' color='#243e63'>A397348</link>, <link href='https://oeis.org/A397349' color='#243e63'>A397349</link>, and <link href='https://oeis.org/A397356' color='#243e63'>A397356</link>.", "reference"),
        p("[2] L. de Moura and S. Ullrich. <i>The Lean 4 Theorem Prover and Programming Language.</i> CADE-28, 2021. "
          "<link href='https://doi.org/10.1007/978-3-030-79876-5_37' color='#243e63'>doi:10.1007/978-3-030-79876-5_37</link>.", "reference"),
    ]

    doc.build(story, onFirstPage=page_frame, onLaterPages=page_frame)
    print(f"Wrote {OUTPUT} ({OUTPUT.stat().st_size:,} bytes)")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="rebuild PDF and assert non-empty valid PDF output")
    args = parser.parse_args()
    build_pdf()
    if args.check:
        data = OUTPUT.read_bytes()
        assert data.startswith(b"%PDF-") and len(data) > 20_000, "Invalid PDF output"
        print("PASS: whitepaper PDF built cleanly")


if __name__ == "__main__":
    main()
