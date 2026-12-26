# What a Concept Leaves Out

*Evidence and Practical Value in Kant’s Judgments about People*

Kevin T.N · Epistemologist, Viet Nam

[Read the paper (PDF, 19 pages)](output/pdf/What-a-Concept-Leaves-Out.pdf) · [Manuscript](manuscript.md) · [Lean proofs](formal/Kant.lean) · [Passage index](passages.csv)

A reader forgets an errand. Did she lose a memory, miss the instruction, or fail to recall it when she needed it? Kant’s own distinctions suggest ways to tell these cases apart.

This paper examines what an observer can infer from a limited record and how its value changes with the decision at hand. It follows selected arguments about memory, achievement, public sympathy, citizenship, war and taste.

## How the analyst enters the picture

Building a model requires choices about what a term means, what produced an observation, which conditions to hold fixed and which alternatives to consider. The analyst’s ability to recognise relevant variables and causal relations determines how much the resulting model can represent. Those choices can themselves be reconstructed and checked.

A failed errand can conceal whether a reader noticed the instruction in the first place. An account of citizenship can omit a qualification that Kant explicitly supplied. In the first case we may need a new observation. In the second we can recover the missing distinction by returning to the text. [Figure 4](figures/trace.svg) traces these two cases.

**Scope of the correction.** Section 15 gives a counterexample to one shortcut. Testing every deletion separately against the original record does not license deleting all those observations together. Reapplying the same questions to the analyst’s own choices reveals where the shortcut fails. The formal results concern specified models and inferences. Whether the analyst chose adequate variables, causal relations and histories remains a separate question.

Lean 4.27.0 checked 65 named results, including supporting lemmas. A separate Python search compared 174,420 combinations of integer weights and error costs. All numerical examples are constructed. Historical and philosophical judgments remain open to examination against the cited texts.

## Finding a claim

| Section | Material | Where to inspect it |
|---|---|---|
| 2–3 | Acquisition of a concept and scope of a definition | [German text by Akademie volume, page and line](passages.csv) |
| 4 | Task-dependent value of information | [Decision losses](output/checks/decisions.csv) and [four states](output/checks/classroom.csv) |
| 5–6 | Practical and physiological inquiries, attention and retention | [Three-stage model](output/checks/memory.csv) |
| 7 | Conditions governing visibility in a record | [Individual assignments](output/checks/archive.csv) and [selection example](output/checks/selection.csv) |
| 8 | Costly public speech | [Spectator cases](output/checks/spectators.csv) |
| 9 | Independent livelihood, further eligibility conditions, burden shares | [Voting comparison](output/checks/eligibility.csv) and [cost sensitivity](output/checks/burdens.csv) |
| 10–11 | Standards and scope of a criticism | Comparison table on page 11 |
| 12–13 | Pair separation and finite checks | [Pairs](output/checks/pairs.csv) and [counts](output/checks/checks.json) |
| 14 | Beliefs and decisions | [Loss switch](output/checks/loss_switch.csv) and [search results](output/checks/stress.json) |
| 15–15.2 | Conditional redundancy and six orders of removal | [Step-by-step records](output/checks/deletion_traces.csv) |
| 15.3–16 | First loss of a distinction and scope of verification | [Two traces](figures/trace.svg) and [proof map](formal/README.md) |

In the pairs CSV, history labels use two binary digits in the order S then L. Preserve leading zeroes when importing into a spreadsheet. Fractions in the decision table are exact. Symbol letters belong to their local model.

## What the proofs establish

See [the verification guide](formal/README.md) for a claim-by-claim map to the [Lean source](formal/Kant.lean). The [dependency log](output/checks/lean.log), [theorem index](output/checks/theorems.csv) and [machine-readable audit](output/checks/lean.json) accompany the PDF. Python results include the [loss comparison](output/checks/loss_switch.csv) and [search summary](output/checks/stress.json).

- Section 13 specifies which histories must be admitted for the product-model objection. A guarantee of opportunity changes the conclusion.
- Section 14 proves the common-minimiser criterion and gives an exact counterexample to equating a change in belief with a gain from information.
- Sections 15.1–15.2 show how removing one observation can make another indispensable. Python checks each step in all six orders against the remaining record. Two end with the timetable and difference tests, four with the direct test alone.
- Sections 15.3–15.4 locate the first stage at which two histories merge if they agree at the end and agreement persists. The histories, starting point and record sequence are supplied by the analyst. New evidence may break persistence.
- Section 16 distinguishes the theorem statements, finite enumeration and historical interpretation.

## Reproduce

For the proofs alone, run the following from the repository root with Lean 4.27.0 and Python 3 available.

```sh
python verify_lean.py
```

The executable can be set with LEAN_EXE. The file imports only Std. The audit indexes every named theorem and fails if any dependency is outside the stated standard set. The distributed results are already computed. Rechecking is optional.

The table data are included. Running `python check_models.py` needs only Python 3. The program enumerates the possible assignments in the finite examples and checks equalities with rational arithmetic. It cannot establish whether a psychological cause is real or a historical interpretation is correct. Run `python counterexamples.py` for the stress search and the six deletion traces. Both programs use only the Python standard library. The independent Lean proofs cover all four propositions under the assumptions given in the paper.

To rebuild the article run `python build.py` with Python 3.12 and the packages listed in requirements.txt. The layout uses Constantia and Calibri from the system font directory. FONT_DIR may specify a licensed directory with the same font files. STIX maths fonts are supplied by Matplotlib. The project distributes no stand-alone fonts. Paragraphs are separated by blank lines. Keep the page comments, one line per displayed formula and the figure identifiers in the Markdown. The builder redraws the vector figures and writes the PDF.

Run `python validate.py` to check file structure, passage links and worked examples. These tests compare the link targets embedded in the manuscript and PDF. Online availability and subscription access can change independently.

## Reading the evidence

The text links point to German primary passages. The references include related scholarship and formal background. Some sources offer only a publisher abstract or bibliographic record without library access. The comparison to Kant concerns the force of particular inferences, independently of any conjecture about his motives.
