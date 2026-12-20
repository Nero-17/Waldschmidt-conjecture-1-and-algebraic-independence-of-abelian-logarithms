import Q484.Criterion.SpecializeEval
import Q484.Local.DiscDegree
import Q484.Local.DiscParameterDegree

namespace Q484.ReceivingFull
open Q484.Local Q484.PositiveSection Q484.Criterion MvPolynomial
noncomputable section

variable {dim n l : ℕ} {T F : Type} [Field F] (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim)) (x : F) (A J : ℕ)
    (p : (Fin l → ℕ) → F) (j : Fin l → ℕ)

/-- The two blocks of the mixed row are an exhaustive relabeling of the
vector variables after specialization of the matrix parameter. -/
def mixedDiscJet : MvPolynomial (Fin n ⊕ T) F :=
  rename e (zeroSpecialize (discJet h x A J p j))

theorem mixedDiscJet_degree :
    (mixedDiscJet e h x A J p j).totalDegree ≤ 2 * (A + J) + A :=
  (totalDegree_rename_le _ _).trans
    ((zeroSpecialize_degree _).trans (discParameterDegree h x A J p j))

theorem mixedDiscJet_coeff (m : Fin dim →₀ ℕ) :
    (mixedDiscJet e h x A J p j).coeff (Finsupp.mapDomain e m) =
      (zeroSpecialize (discJet h x A J p j)).coeff m := by
  rw [mixedDiscJet, coeff_rename_mapDomain e e.injective]

theorem mixedDiscJet_eval (v : Fin n ⊕ T → F) :
    eval v (mixedDiscJet e h x A J p j) =
      eval (discParameter (v ∘ e)) (discJet h x A J p j) := by
  rw [mixedDiscJet, eval_rename, zeroSpecialize_eval]

theorem mixedDiscJet_map_eval {L : Type} [Field L] (σ : F →+* L) (v : Fin n ⊕ T → L) :
    eval v (MvPolynomial.map σ (mixedDiscJet e h x A J p j)) =
      eval (discParameter (v ∘ e)) (discJet h (σ x) A J (σ ∘ p) j) := by
  have hm (Q : MvPolynomial (Fin dim) F) :
      MvPolynomial.map σ (rename e Q) = rename e (MvPolynomial.map σ Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha => simp only [map_mul, rename_X, MvPolynomial.map_X, ha]
  rw [mixedDiscJet, hm, eval_rename, zeroSpecialize_map_eval, Q484.Local.discJet_map]

end
end Q484.ReceivingFull
