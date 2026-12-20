import Q484.Crystal.ExceptionNeroCupN7Cover
import Q484.Crystal.ExceptionNeroCupN7Raw
import Q484.CrystalFull.TransportActionDet
import Q484.Crystal.ExceptionNeroCupN7Top
import Q484.Crystal.ExceptionNeroCupN7Layer
import Q484.Crystal.TraceTransportRealized

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (M : WeierstrassCurve.Affine R) [M.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "S" => pdAffineIntersection M

set_option maxHeartbeats 9000000
theorem cupN7_det {L N A : Type*} {J : Ideal R} {n : ℕ}
    (Q : PrimitiveCover R M.CoordinateRing (pdInfinityRing M) S U V T L N A)
    (i : L) (j : N) (g : DividedPowers J) (real : Q.realized g n)
    (nil : ∀ t ∈ J.map (algebraMap R T), IsNilpotent t)
    (a : Uˣ) (c : Vˣ)
    (cong : Q.both.f (Q.l i) (pdLocY M S) * algebraMap V T (c : V) -
      pdLocY W T * algebraMap U T (a : U) ∈ J.map (algebraMap R T))
    (b d : R × R)
    (one : Q.homologyMap i j ((traceTransportBasis M).equiv (1,0)) = (traceTransportBasis W).equiv b)
    (two : Q.homologyMap i j ((traceTransportBasis M).equiv (0,1)) = (traceTransportBasis W).equiv d) :

    -3 * (b.1*d.2 - b.2*d.1) = -3 := by
  obtain ⟨δ,norm,ex,deg⟩ := cupN7_cover W M Q i j g real nil a c cong
  obtain ⟨ε,ω,_,canon,_,_,_,_,hε,_,_,_⟩ := transport_curve_canonical_generator M
  rw [canon] at hε
  obtain ⟨δ₀,v,_,cv,_,_,_,_,hδ,_,_,_⟩ := transport_curve_canonical_generator W
  rw [cv] at hδ
  have span (t : T) : δ t • KaehlerDifferential.map R R U T
      (traceTransportBasis W).ω.val.1.1 = D R T t := by
    have e := congrArg δ.liftKaehlerDifferential (hδ t)
    rw [map_smul,norm,smul_eq_mul,mul_one,δ.liftKaehlerDifferential_comp_D] at e
    rw [← e,hδ]
  obtain ⟨normal,left,right⟩ := transport_chart_coeff W δ span
  let B := traceTransportBasis W
  let A₀ := traceTransportBasis M
  have rep (x y : R × R) (eq : Q.homologyMap i j (A₀.equiv x) = B.equiv y) :
      ∃ u : U × V, (Q.cycles i j (A₀.vector x)).val - (B.vector y).val =
        kahlerTotalD R U V T u := by
    have h := congrArg (curveCechForms R U V T) eq
    simp only [PrimitiveCover.homologyMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,trace_basis_forms_equiv] at h
    change Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R U V T) _
      (kahlerTotalSquare R U V T)) (Q.cycles i j (A₀.vector x)) =
      Submodule.Quotient.mk (B.vector y) at h
    rw [Submodule.Quotient.eq] at h
    obtain ⟨u,hu⟩ := h
    exact ⟨u,congrArg Subtype.val hu.symm⟩
  obtain ⟨u,hu⟩ := rep (1,0) b one
  obtain ⟨w,hw⟩ := rep (0,1) d two
  have changePair := transport_raw_descend B δ _ _ _ _ u w hu hw ex left right
  have e₁ : A₀.vector (1,0) = A₀.ω := by
    change (1:R) • A₀.ω + (0:R) • A₀.η = _
    rw [one_smul,zero_smul,add_zero]
  have e₂ : A₀.vector (0,1) = A₀.η := by
    change (0:R) • A₀.ω + (1:R) • A₀.η = _
    rw [one_smul,zero_smul,zero_add]
  rw [e₁,e₂,cupN7_raw A₀ B Q i j ε δ real ex hε span] at changePair
  have eq := changePair.trans (transport_raw_rows W δ normal b d)
  rw [← eq]
  exact deg

end Q484.Crystal.NeroFirstCopy
