import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H1_R1

/-
Credit: @Energetix39

The hypotheses 300 < q and q < 128 contradict each other, so any bound works.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H1_R1.H2 := by
  intro q hq
  exact ⟨0, fun n _ _ _ _ S _ h => absurd h (by omega)⟩
