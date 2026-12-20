import Q484.SingleCrystal.StreamDirectionArch
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Crystal Q484.HeightGrid Q484.Height
variable {S I J : Type} [Fintype S] [DecidableEq S] {d : ℕ}
    (h : Fin d ≃ Letter S) (A : Frame ℂ)

theorem streamDirectionSmallArch (ha : A.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D L : ℕ} (lift : S × Fin 5 ↪ MarkParam I J)
      (hL : L ≤ D+1) (x : MarkParam I J → Fin L),
      let y := streamDirectionSmallNode lift hL x
      let M := manyBoxBasis h A (fun u => A * manyNodeMatrix ℂ y u)
      ∃ Z : Matrix (Fin d) (Fin d) ℂ, Z * M = 1 ∧
        (∀ i j, ‖M i j‖ ≤ C * (1+(L:ℝ))^5) ∧ (∀ i j, ‖Z i j‖ ≤ C * (1+(L:ℝ))^5) := by
  obtain ⟨C,hC,all⟩ := streamDirectionArch h A ha
  refine ⟨C,hC,?_⟩
  intro D L lift hL x y M
  refine all L (Nat.cast_nonneg _) (fun s t => (manyNodeNat y s t : ℂ)) ?_
  intro s t
  rw [Complex.norm_natCast]
  exact_mod_cast (show manyNodeNat y s t ≤ L from (x (lift (s,t))).isLt.le)

#print axioms streamDirectionSmallArch
end Q484.CompareFull
