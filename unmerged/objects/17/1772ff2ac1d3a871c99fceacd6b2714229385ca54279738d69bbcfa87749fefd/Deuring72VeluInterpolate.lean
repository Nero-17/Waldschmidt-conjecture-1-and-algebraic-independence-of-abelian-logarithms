import Q484.CrystalFull.Deuring72VeluIntegral
import Q484.Crystal.InfPoints

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine IsLocalRing
set_option maxHeartbeats 1200000

theorem deuring72_velu_interpolate {R K G : Type} [CommRing R] [IsLocalRing R] [Field K]
    [DecidableEq (ResidueField R)] [IsAlgClosed (ResidueField R)]
    (i : R →+* K) (inj : Function.Injective i)
    (W : WeierstrassCurve (ResidueField R)) [W.IsElliptic]
    (g : G → W.toAffine.Point) (sur : Function.Surjective g)
    (a b : ResidueField R) (ha : a ≠ 0) (X Y : G → K)
    (lift : ∀ P, g P ≠ 0 → ∃ x y : R, i x = X P ∧ i y = Y P ∧
        residue R x = a * affineCoords W.toAffine (g P) false + b)
    (a₂ : R) (a₄ a₆ : K)
    (eq : ∀ P, g P ≠ 0 →
      Y P ^ 2 = X P ^ 3 + i a₂ * X P ^ 2 + a₄ * X P + a₆) :
    ∃ A B : R, i A = a₄ ∧ i B = a₆ ∧
      ∀ P, g P ≠ 0 → ∀ x y : R, i x = X P → i y = Y P →
        residue R y ^ 2 = residue R x ^ 3 + residue R a₂ * residue R x ^ 2 +
          residue R A * residue R x + residue R B := by
  have point (t : ResidueField R) : ∃ x y : R, residue R x = a*t+b ∧
      i (y^2 - x^3 - a₂*x^2) = a₄ * i x + a₆ := by
    obtain ⟨z,hz⟩ := affine_exists_y W.toAffine t
    obtain ⟨P,hP⟩ := sur (.some t z hz)
    have hn : g P ≠ 0 := by rw [hP]; intro h; cases h
    obtain ⟨x,y,hx,hy,hr⟩ := lift P hn
    rw [hP] at hr
    refine ⟨x,y,hr,?_⟩
    rw [map_sub,map_sub,map_pow,map_pow,map_mul,map_pow,hx,hy]
    linear_combination eq P hn
  obtain ⟨x,y,hx,hy⟩ := point 1
  obtain ⟨s,t,hs,ht⟩ := point 0
  have unit : IsUnit (x-s) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_sub,hx,hs,mul_one,mul_zero,zero_add,add_sub_cancel_right] using ha
  obtain ⟨u,hu⟩ := unit
  have inv : (i x - i s) * i (↑u⁻¹ : R) = 1 := by
    rw [← map_sub,← map_mul,← hu,show (↑u : R) * ↑u⁻¹ = 1 from u.val_inv,map_one]
  let A := ((y^2 - x^3 - a₂*x^2) - (t^2 - s^3 - a₂*s^2)) * (↑u⁻¹ : R)
  have hA : i A = a₄ := by
    unfold A
    rw [map_mul,map_sub,hy,ht]
    linear_combination a₄ * inv
  let B := t^2 - s^3 - a₂*s^2 - A*s
  have hB : i B = a₆ := by
    unfold B
    rw [map_sub,ht,map_mul,hA]
    ring
  refine ⟨A,B,hA,hB,?_⟩
  intro P hp p q hq hq'
  have h : q^2 = p^3 + a₂*p^2 + A*p + B := by
    apply inj
    simp only [map_pow,map_add,map_mul,hq,hq',hA,hB]
    exact eq P hp
  simpa only [map_pow,map_add,map_mul] using congrArg (residue R) h

#print axioms deuring72_velu_interpolate
end Q484.CrystalFull
