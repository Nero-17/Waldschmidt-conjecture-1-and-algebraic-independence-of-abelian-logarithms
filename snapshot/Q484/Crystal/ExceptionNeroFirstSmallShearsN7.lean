import Q484.Crystal.Unipotent

namespace Q484.Crystal.NeroFirstCopy

theorem firstSmallShearsN7 {I L R K : Type} [Field R] [Field K] (j : R →+* K)
    (V : I × Fin 4 → Matrix (Fin 2) (Fin 2) K) (f : L → I × Fin 4)
    (det : ∀ a, (V a).det = 1) (small : ∀ a r c, V a r c ∈ j.range) :
    ∃ Γ : L × Fin 5 → R, (∀ l, fiveShears (fun i => j (Γ (l,i))) = V (f l)) ∧
      ∀ l l', f l = f l' → ∀ i, Γ (l,i) = Γ (l',i) := by
  classical
  have aux (a : I × Fin 4) : ∃ z : Fin 5 → R, fiveShears (j ∘ z) = V a := by
    have lift (r c : Fin 2) : ∃ x, j x = V a r c := small a r c
    choose x hx using lift
    let M := Matrix.of x
    have hM : M.map j = V a := by ext r c; exact hx r c
    have hd : M.det = 1 := by
      apply j.injective
      rw [show j M.det = (M.map j).det from j.map_det M, hM, det, map_one]
    obtain ⟨z,hz⟩ := fiveShears_surj M hd
    refine ⟨z, ?_⟩
    rw [← hM, ← hz]
    simp only [fiveShears, Matrix.map_mul, Function.comp_apply]
    congr 4 <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [upperShear,lowerShear]
  choose z hz using aux
  refine ⟨fun p => z (f p.1) p.2, fun l => hz (f l), ?_⟩
  intro l l' he i
  exact congrArg (fun a => z a i) he

#print axioms firstSmallShearsN7
end Q484.Crystal.NeroFirstCopy
