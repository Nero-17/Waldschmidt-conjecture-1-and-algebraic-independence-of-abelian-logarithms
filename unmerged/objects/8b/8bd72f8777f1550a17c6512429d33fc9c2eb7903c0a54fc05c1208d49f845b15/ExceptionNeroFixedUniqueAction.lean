import Q484.Crystal.ExceptionNeroRealizationSourceJoint
import Q484.Crystal.ExceptionNeroRealizationSourceDen
import Q484.MixedSlots.ThreeShiftJointLiftN6

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Height Q484.JointCrystal Q484.CrystalFull MvPolynomial Filter
open scoped Classical
attribute [local instance] primeFact
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)

theorem fixedUniqueAction (hB : ∀ a, (B a).det ≠ 0) (den : ℕ) (hden : 0 < den)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • sourceT w first e B i j)
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {W : Option I → WeierstrassCurve.Affine K} (b : ∀ i, CurveBetti (W i) L)
    (G : ℕ → Type) [∀ r, Group (G r)] (N : ℕ → ℕ) (pool : ℕ → Finset ℕ)
    [∀ r, ∀ p : ↥(pool r), Fact p.val.Prime]
    (g : ∀ r, G r →* (Matrix (Fin d) (Fin d) (ZMod (N r)))ˣ)
    (hd : ∀ᶠ r in atTop, ∀ p : ↥(pool r), p.val ∣ N r)
    (restrict : ∀ r, (L ≃ₐ[K] L) → G r)
    (large : ∀ n : ℕ, ∀ᶠ r in atTop, ∀ p : ↥(pool r), n ≤ p.val)
    (joint : ∀ᶠ r in atTop, ∀ p : ↥(pool r), ∀ hp : p.val ∣ N r,
      let l : Nat.Primes := ⟨p.val,Fact.out⟩
      let R := fun a => (B a).map (fun q => (q.num : ZMod p.val) / q.den)
      let S := fun a => ((B a)⁻¹).map (fun q => (q.num : ZMod p.val) / q.den)
      let E := sourceE w first e R
      let P := sourceP w first e S
      GoodPlace b l ∧
      (∀ γ a, (threeShiftMatrix (g r) hp (restrict r γ)).val * E a =
        E a * (b (some (original w first a).1)).finiteMatrix p.val l.property.ne_zero γ) ∧
      (∀ γ, reducedPair b l none γ = 1 →
        (threeShiftMatrix (g r) hp (restrict r γ)).val *
          (1 - ∑ a, E a * P a) = 1 - ∑ a, E a * P a)) :
    ∀ u : I × Fin 5 → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(pool r),
      ((D.map (eval u)).det : ZMod p.val) ≠ 0 →
      ∃ (γ : G r) (M : Matrix (Fin d) (Fin d) (ZMod p.val)) (c : ZMod p.val),
        (D.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
        ∀ v, (if hl : p.val ∣ N r then threeShiftRho (g r) hl k else 1) γ v = (Q484.General.tensorMatrix k M).mulVec v := by
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((sourceJoint w first e B hB den D h).and (sourceDen B hden))
  intro u
  filter_upwards [large n,joint,hd] with r hr hj hdv
  intro p _
  let l : Nat.Primes := ⟨p.val,Fact.out⟩
  have hp := hdv p
  obtain ⟨good,act,rest⟩ := hj p hp
  obtain ⟨γ,M,c,hc,hρ⟩ := threeShiftJointLiftN6 b l good (g r) hp (restrict r)
    (sourceE w first e (fun a => (B a).map (fun q => (q.num : ZMod p.val) / q.den)))
    (sourceP w first e (fun a => ((B a)⁻¹).map (fun q => (q.num : ZMod p.val) / q.den)))
    (fun a => (original w first a).1) act rest D u (den : ZMod p.val) ((hn p.val (hr p)).1 u)
  refine ⟨γ,M,c,hc,?_⟩
  rw [dif_pos hp]
  exact hρ k

end Q484.Crystal.NeroFirstCopy
