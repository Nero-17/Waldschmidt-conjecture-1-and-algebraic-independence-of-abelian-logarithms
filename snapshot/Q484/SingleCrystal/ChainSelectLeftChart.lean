import Q484.SingleCrystal.ChainSelectActual
import Q484.HeightComplex.MarkedEllipticChart

namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private theorem selectNonzeroCubic (a b : ℂ) :
    ∃ x : ℂ, x ≠ 0 ∧ x^3 + a*x + b ≠ 0 := by
  by_contra! h
  have he : (12 : ℂ) = 0 := by
    linear_combination h 1 one_ne_zero - 2 * h 2 (by norm_num) + h 3 (by norm_num)
  norm_num at he

theorem chainSelectLeftChart {K D I : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field D] [Algebra K D] [Algebra D ℂ] [DecidableEq D]
    (J : I → Type) (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (M : ManyNodeVectorModel K)
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (d : CurveBetti (markedShort g₂ g₃) D)
    (aff : ∀ z, data.S z ≠ 0 → ∃ h, d.exp z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ d.exp z = 0)
    (hz : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) :
    ∃ C : EllipticChart J, C.S = data.S ∧ C.X = data.X ∧ C.Y = data.Y ∧
      C.ζ = data.ζ ∧ C.g₂ = algebraMap K ℂ g₂ ∧
      ∀ i j, C.s i j = -2 * C.X (C.q i j) / C.Y (C.q i j) := by
  let W := ((markedShort g₂ g₃).baseChange D).baseChange ℂ
  letI : W.IsElliptic := by
    constructor
    simp only [W,WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ]
    exact ((WeierstrassCurve.IsElliptic.isUnit (W := markedShort g₂ g₃)).map
      (algebraMap K D)).map (algebraMap D ℂ)
  obtain ⟨x,hx,h⟩ := selectNonzeroCubic W.a₄ W.a₆
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3 + W.a₄*x + W.a₆) (show 0 < 2 by decide)
  have ny : y ≠ 0 := fun e => h (by rw [← hy,e]; norm_num)
  have hp : W.Nonsingular x y := by
    rw [← equation_iff_nonsingular,equation_iff]
    simp only [W,WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort,map_zero,
      zero_mul,add_zero,zero_add] at hy ⊢
    exact hy
  obtain ⟨z,hz'⟩ := d.hexp (.some x y hp)
  have hs : data.S z ≠ 0 := by rw [ne_eq,zeros,hz']; intro eq; cases eq
  obtain ⟨_,ha⟩ := aff z hs
  rw [hz'] at ha
  injection ha with ex ey
  have nx : data.X z ≠ 0 := ex ▸ hx
  have ny' : data.Y z ≠ 0 := fun e => ny (by rw [ey,e,zero_div])
  exact ⟨data.markedChart (J:=J) (fun _ _ => z) (fun _ _ => hs) (fun _ _ => nx)
    (fun _ _ => ny') hz,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

#print axioms chainSelectLeftChart
end Q484.JointCrystal
