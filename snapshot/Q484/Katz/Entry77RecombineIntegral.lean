import Q484.Katz.Entry77Recombine
import Q484.Katz.Entry77SplitDegree
import Q484.CrystalFull.JetHeight

namespace Q484.Katz
open MvPolynomial Q484.CrystalFull
variable {F : Type} [Field F]

private theorem entry77_rename_mem {U V : Type} (f : U → V) (hf : Function.Injective f)
    {p : MvPolynomial U F} {A : Subring F} (hp : p ∈ jetIntegral _ A) :
    rename f p ∈ jetIntegral _ A := by
  intro d
  by_cases hd : (rename f p).coeff d = 0
  · rw [hd]; exact A.zero_mem
  obtain ⟨b,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [coeff_rename_mapDomain _ hf]
  exact hp b

variable (q : MvPolynomial Entry77Vars F)
    (Q : (Entry77Vars →₀ ℕ) → MvPolynomial (Fin 2 × Fin 3) F)

theorem entry77Recombine_degree {D : ℕ} (h : ∀ m ∈ q.support, (Q m).totalDegree ≤ D) :
    (entry77Recombine q Q).totalDegree ≤ q.totalDegree + D := by
  unfold entry77Recombine
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro m hm
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_rename_le _ _).trans ((Nat.le_add_right _ _).trans (entry77SplitDegree q hm)))
    ((totalDegree_rename_le _ _).trans (h m hm)))

theorem entry77Recombine_sup :
    (entry77Recombine q Q).totalDegree ≤ q.totalDegree + q.support.sup (fun m => (Q m).totalDegree) :=
  entry77Recombine_degree q Q (fun m hm => Finset.le_sup (f := fun m => (Q m).totalDegree) hm)

theorem entry77Recombine_integral {A : Subring F} {b₀ den : ℕ}
    (hq : C (b₀ : F) * q ∈ jetIntegral _ A)
    (hQ : ∀ m ∈ q.support, C (den : F) * Q m ∈ jetIntegral _ A) :
    C ((b₀ * den : ℕ) : F) * entry77Recombine q Q ∈ jetIntegral _ A := by
  classical
  rw [entry77Recombine,Finset.mul_sum]
  refine (jetIntegral _ A).sum_mem fun m hm => ?_
  have hf : C (b₀ : F) * entry77Fixed q m ∈ jetIntegral _ A := by
    rw [entry77Fixed,C_mul_monomial]
    intro d
    rw [coeff_monomial]
    split
    · have h := hq m
      rw [coeff_C_mul] at h
      exact h
    · exact A.zero_mem
  have h₁ := entry77_rename_mem (entry77SplitEquiv ∘ Sum.inl)
    (entry77SplitEquiv.injective.comp Sum.inl_injective) hf
  have h₂ := entry77_rename_mem (entry77SplitEquiv ∘ Sum.inr)
    (entry77SplitEquiv.injective.comp Sum.inr_injective) (hQ m hm)
  rw [map_mul,rename_C] at h₁ h₂
  rw [Nat.cast_mul,map_mul,mul_mul_mul_comm]
  exact (jetIntegral _ A).mul_mem h₁ h₂

#print axioms entry77Recombine_integral
#print axioms entry77Recombine_sup
end Q484.Katz
