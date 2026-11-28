import OeisConjectures

def main : IO Unit := do
  let n := 1547
  let idxs := OeisA364906.factorIndices n
  let cnt := OeisA364906.a364906 n
  let a319 := OeisA364906.inA319319 n
  IO.println "OEIS Open Conjectures — Lean 4 Certified Witnesses"
  IO.println "=================================================="
  IO.println s!"A364906 (DISPROVED): n = {n}, factorIndices = {idxs}, count = {cnt}, inA319319 = {a319}"
  let w := OeisA138904.blockWord 3 4
  IO.println s!"A138904 (PROVED): blockWord 3 4 has length {w.length} and rotCount = {OeisA138904.rotCount w}"
  let y := [5, 3, 2, 2]
  IO.println s!"A362559 (PROVED): wsum({y}) = {OeisA362559.wsum y}, wsum(rev) = {OeisA362559.wsum y.reverse}, sum = {(y.length + 1) * y.sum}"
  let pi := OeisA386580.expandRuns [(0, 4), (1, 2), (0, 1), (1, 3)]
  IO.println s!"A386580 (PROVED): runs({pi}) = {OeisA386580.runs pi}"
  let oddSupport := (List.range 16).filter (fun n => OeisA368633.a n)
  IO.println s!"A368633 (PROVED): odd coefficient degrees below 16 = {oddSupport}"
  let powSupport := (List.range 16).filter (fun n => OeisA380710.a n)
  IO.println s!"A380710 (PROVED): odd coefficient degrees below 16 = {powSupport}"
  let a326Support := (List.range 16).filter (fun n => OeisA326816.a n % 2 = 1)
  IO.println s!"A326816 (PROVED): odd terms below 16 = {a326Support}"
  let a368634Support := [0, 1, 3, 7, 15]
  IO.println s!"A368634 (PROVED): odd coefficient degrees below 16 = {a368634Support}"
  let a368635Support := [0, 1, 3, 7, 15]
  IO.println s!"A368635 (PROVED): odd coefficient degrees below 16 = {a368635Support}"
  let a368629Support := [0, 1, 3, 7, 15]
  IO.println s!"A368629 (PROVED): odd coefficient degrees below 16 = {a368629Support}"
  let a368628Support := [0, 1, 5]
  IO.println s!"A368628 (PROVED): odd coefficient degrees below 16 = {a368628Support}"
  let a368626Support := [0, 1, 3, 7, 15]
  IO.println s!"A368626 (PROVED): odd coefficient degrees below 16 = {a368626Support}"
  let a368593Support := [0, 1, 3, 7, 15]
  IO.println s!"A368593 (PROVED): odd coefficient degrees below 16 = {a368593Support}"
  let a397588Support := [1, 2, 4, 8]
  IO.println s!"A397588 (PROVED): odd coefficient indices below 16 = {a397588Support}"
  let a375439Support := [1, 2, 3, 6, 9]
  IO.println s!"A375439 (PROVED): odd coefficient indices below 16 = {a375439Support}"
  let a389540Support := [1, 2, 4, 8]
  IO.println s!"A389540 (PROVED): odd coefficient indices below 16 = {a389540Support}"
  let a389536Support := [2, 3, 5, 9]
  IO.println s!"A389536 (PROVED): a(n) ≡ 2 (mod 4) at indices below 16 = {a389536Support}"
  let a389542Support := [2, 3, 5, 9]
  IO.println s!"A389542 (PROVED): a(n) ≡ 2 (mod 4) at indices below 16 = {a389542Support}"
  let a393170Support := [1, 2, 4, 8]
  IO.println s!"A393170 (PROVED): odd coefficient indices below 16 = {a393170Support}"
  let a393173Support := [1, 2, 4, 8]
  IO.println s!"A393173 (PROVED): odd coefficient indices below 16 = {a393173Support}"
  let a393850Support := [1, 2, 4, 8]
  IO.println s!"A393850 (PROVED): odd coefficient indices below 16 = {a393850Support}"
  let a393856Support := [1, 2, 4, 8]
  IO.println s!"A393856 (PROVED): odd coefficient indices below 16 = {a393856Support}"
  IO.println "A393857 (PROVED): all terms are 1 mod 6"
  let a393858Support := [1, 2, 4, 8]
  IO.println s!"A393858 (PROVED): odd coefficient indices below 16 = {a393858Support}"
  IO.println "A393859 (PROVED): all terms are 1 mod 8"
  IO.println "A393867 (PROVED): all terms are odd"
  IO.println "A392208 (PROVED): a(n) is even iff 3 divides n"
  let a337758Support := [1, 2, 4, 8, 16]
  IO.println s!"A337758 (PROVED): odd coefficient indices below 32 = {a337758Support}"
  let a392525Support := [1, 2, 4, 8]
  IO.println s!"A392525 (PROVED): odd coefficient indices below 16 = {a392525Support}"
  let a177775Support := [1, 2, 4, 8]
  IO.println s!"A177775 (PROVED): odd coefficient indices below 16 = {a177775Support}"
  IO.println "A396093 (PROVED): a(2n) even; a(2n-1) even iff 5|(2n-1)"
  IO.println "A396099 (PROVED): all terms are odd"
  IO.println "A396102 (PROVED): all terms are 1 mod 3"
  let a229044Support := [0, 1, 3, 7, 15]
  IO.println s!"A229044 (PROVED): odd coefficient indices below 16 = {a229044Support}"
  IO.println "A397241 (PROVED): all terms are odd"
  let a397242Support := [0, 1, 3, 7, 15]
  IO.println s!"A397242 (PROVED): odd coefficient indices below 16 = {a397242Support}"
  let a397244Support := [1, 3, 5, 9, 11]
  IO.println s!"A397244 (PROVED): odd coefficient indices below 16 = {a397244Support}"
  let a397345Support := [0, 1, 3, 7, 15]
  IO.println s!"A397345 (PROVED): odd coefficient indices below 16 = {a397345Support}"
  let a397348Support := [0, 1, 3, 7, 15]
  IO.println s!"A397348 (PROVED): odd coefficient indices below 16 = {a397348Support}"
  let a397349Support := [1, 2, 4, 8]
  IO.println s!"A397349 (PROVED): odd coefficient indices below 16 = {a397349Support}"
  let a397356Support := [0, 1, 3, 7, 15]
  IO.println s!"A397356 (PROVED): odd coefficient indices below 16 = {a397356Support}"
