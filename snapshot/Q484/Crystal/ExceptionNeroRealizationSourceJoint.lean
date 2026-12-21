import Q484.Crystal.ExceptionNeroRealizationSourceClear
import Q484.Crystal.ExceptionNeroRealizationSourceBlock

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots MvPolynomial Filter
open scoped Classical
set_option maxHeartbeats 1400000
variable {I J : Type} [Fintype I] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)

theorem sourceInverse (hB : ∀ a, (B a).det ≠ 0) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime] (a : I × Fin 4),
      (B a).map (fun q => (q.num : ZMod l) / q.den) *
        ((B a)⁻¹).map (fun q => (q.num : ZMod l) / q.den) = 1 := by
  have large (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ) :
      ∀ᶠ l : ℕ in atTop, ∀ a i j, (A a i j).den < l :=
    eventually_all.mpr fun a => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [large B,large (fun a => (B a)⁻¹)] with l hb hi
  intro inst a
  ext r s
  have h : reduces ((B a * (B a)⁻¹) r s)
      (((B a).map (fun q => (q.num : ZMod l) / q.den) *
        ((B a)⁻¹).map (fun q => (q.num : ZMod l) / q.den)) r s) := by
    simp only [Matrix.mul_apply, Matrix.map_apply]
    exact reducesSum _ fun t => reducesMul (reducesRat _ (hb a r t)) (reducesRat _ (hi a t s))
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB a))] at h
  apply reducesUnique h
  exact ⟨(1 : Matrix (Fin 2) (Fin 2) ℤ) r s, 1, by simp,
    by by_cases hr : r = s <;> simp [Matrix.one_apply,hr],
    by by_cases hr : r = s <;> simp [Matrix.one_apply,hr]⟩

theorem sourceJoint [Fintype J] (hB : ∀ a, (B a).det ≠ 0) (den : ℕ)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • sourceT w first e B i j) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime] (u : I × Fin 5 → ℤ),
      let R := fun a => (B a).map (fun q => (q.num : ZMod l) / q.den)
      let S := fun a => ((B a)⁻¹).map (fun q => (q.num : ZMod l) / q.den)
      (D.map (eval u)).map (Int.castRingHom (ZMod l)) =
        (den : ZMod l) • (1 + ∑ a, sourceE w first e R a *
          (fiveShears (fun t => (u ((original w first a).1,t) : ZMod l)) - 1) *
          sourceP w first e S a) := by
  filter_upwards [sourceClear w first e B den D h,sourceInverse B hB] with l clear inv
  intro inst u R S
  rw [clear u]
  exact congrArg (fun M => (den : ZMod l) • M)
    (sourceBlock w first e R S (fun i => fiveShears (fun t => (u (i,t) : ZMod l))) (fun a => inv a))

end Q484.Crystal.NeroFirstCopy
