import Q484.CrystalFull.JetModelHenselCharts
import Q484.CrystalFull.JetModelStrictSplit
import Q484.CrystalFull.JetModelEtaleTorsion
import Q484.Crystal.TraceCount
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1300000

theorem jetModelAffineSize {G : Type} [AddCommGroup G] {N : ℕ} (hn : 0 < N)
    (size : Nat.card {P : G // N • P = 0} = N^2) :
    Finite {P : G // N • P = 0 ∧ P ≠ 0} ∧ Nat.card {P : G // N • P = 0 ∧ P ≠ 0} + 1 = N^2 := by
  classical
  letI : Finite {P : G // N • P = 0} := Nat.finite_of_card_ne_zero
    (size.trans_ne (pow_ne_zero _ hn.ne'))
  let s : {P : G // N • P = 0 ∧ P ≠ 0} → {P : G // N • P = 0} := fun p => ⟨p.val,p.property.1⟩
  letI : Finite {P : G // N • P = 0 ∧ P ≠ 0} :=
    Finite.of_injective s (fun _ _ e => Subtype.ext (congrArg Subtype.val e))
  letI := Fintype.ofFinite {P : G // N • P = 0 ∧ P ≠ 0}
  let e : Option {P : G // N • P = 0 ∧ P ≠ 0} ≃ {P : G // N • P = 0} :=
    { toFun := fun p => match p with
      | none => ⟨0,smul_zero N⟩
      | some q => s q
      invFun := fun p => if h : p.val = 0 then none else some ⟨p.val,p.property,h⟩
      left_inv := by
        rintro (_|q)
        · simp
        · simp [s,q.property.2]
      right_inv := by
        intro p
        by_cases h : p.val = 0
        · simp only [dif_pos h]; exact Subtype.ext h.symm
        · simp only [dif_neg h]; rfl }
  refine ⟨inferInstance,?_⟩
  have h := (Nat.card_congr e).trans size
  rwa [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card] at h

theorem jetModelSplitRing {I A : Type} [CommRing A] [Nontrivial A] [Fintype I] :
    Algebra.Etale A (I → A) ∧ Module.Finite A (I → A) := by
  exact ⟨inferInstance,inferInstance⟩
end Q484.CrystalFull
