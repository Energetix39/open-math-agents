import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-
Credit: @Energetix39

Since q ≤ 300 < 9450, q % 9450 = q, and no listed residue is at most 300, so this bounded case is empty.
-/

theorem OMA.solution :
    OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro q hq hm
  exfalso
  have h : q % 9450 = q := Nat.mod_eq_of_lt (by omega)
  rw [h] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega
