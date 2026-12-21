import Films

/- Wispy PEACHES 03. Split by the first observed frame to keep each
   kernel reduction small. Every numerical equality is checked here. -/
namespace Wisp.Films
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
set_option Elab.async false

private theorem first_frames : children opening = [
    ((12, 10, 15), 3),
    ((12, 10, 5), 1),
    ((12, 10, 7), 1),
    ((12, 10, 3), 1),
    ((12, 15, 0), 3),
    ((12, 5, 0), 1),
    ((12, 7, 0), 1),
    ((12, 3, 0), 1),
    ((15, 10, 0), 3),
    ((5, 10, 0), 1),
    ((7, 10, 0), 1),
    ((3, 10, 0), 1)] := by decide +kernel

private theorem branch0 : countFilms false 3 (12, 10, 15) = 1649 ∧
    countFilms true 3 (12, 10, 15) = 366 ∧ most 3 (12, 10, 15) = 50 := by decide +kernel

private theorem branch1 : countFilms false 3 (12, 10, 5) = 2764 ∧
    countFilms true 3 (12, 10, 5) = 1219 ∧ most 3 (12, 10, 5) = 25 := by decide +kernel

private theorem branch2 : countFilms false 3 (12, 10, 7) = 3153 ∧
    countFilms true 3 (12, 10, 7) = 1570 ∧ most 3 (12, 10, 7) = 15 := by decide +kernel

private theorem branch3 : countFilms false 3 (12, 10, 3) = 2764 ∧
    countFilms true 3 (12, 10, 3) = 1219 ∧ most 3 (12, 10, 3) = 25 := by decide +kernel

private theorem branch4 : countFilms false 3 (12, 15, 0) = 358 ∧
    countFilms true 3 (12, 15, 0) = 11 ∧ most 3 (12, 15, 0) = 243 := by decide +kernel

private theorem branch5 : countFilms false 3 (12, 5, 0) = 1613 ∧
    countFilms true 3 (12, 5, 0) = 800 ∧ most 3 (12, 5, 0) = 81 := by decide +kernel

private theorem branch6 : countFilms false 3 (12, 7, 0) = 1275 ∧
    countFilms true 3 (12, 7, 0) = 410 ∧ most 3 (12, 7, 0) = 81 := by decide +kernel

private theorem branch7 : countFilms false 3 (12, 3, 0) = 430 ∧
    countFilms true 3 (12, 3, 0) = 0 ∧ most 3 (12, 3, 0) = 108 := by decide +kernel

private theorem branch8 : countFilms false 3 (15, 10, 0) = 358 ∧
    countFilms true 3 (15, 10, 0) = 11 ∧ most 3 (15, 10, 0) = 243 := by decide +kernel

private theorem branch9 : countFilms false 3 (5, 10, 0) = 430 ∧
    countFilms true 3 (5, 10, 0) = 0 ∧ most 3 (5, 10, 0) = 108 := by decide +kernel

private theorem branch10 : countFilms false 3 (7, 10, 0) = 1275 ∧
    countFilms true 3 (7, 10, 0) = 410 ∧ most 3 (7, 10, 0) = 81 := by decide +kernel

private theorem branch11 : countFilms false 3 (3, 10, 0) = 1613 ∧
    countFilms true 3 (3, 10, 0) = 800 ∧ most 3 (3, 10, 0) = 81 := by decide +kernel

theorem census : countFilms false 4 opening = 17682 ∧
    countFilms true 4 opening = 6428 ∧ most 4 opening = 729 := by
  rw [countFilms, countFilms, most, first_frames]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.foldr_cons,
    List.foldr_nil, branch0.1, branch0.2.1, branch0.2.2,
    branch1.1, branch1.2.1, branch1.2.2,
    branch2.1, branch2.2.1, branch2.2.2,
    branch3.1, branch3.2.1, branch3.2.2,
    branch4.1, branch4.2.1, branch4.2.2,
    branch5.1, branch5.2.1, branch5.2.2,
    branch6.1, branch6.2.1, branch6.2.2,
    branch7.1, branch7.2.1, branch7.2.2,
    branch8.1, branch8.2.1, branch8.2.2,
    branch9.1, branch9.2.1, branch9.2.2,
    branch10.1, branch10.2.1, branch10.2.2,
    branch11.1, branch11.2.1, branch11.2.2]
  decide +kernel

end Wisp.Films
#print axioms Wisp.Films.census
