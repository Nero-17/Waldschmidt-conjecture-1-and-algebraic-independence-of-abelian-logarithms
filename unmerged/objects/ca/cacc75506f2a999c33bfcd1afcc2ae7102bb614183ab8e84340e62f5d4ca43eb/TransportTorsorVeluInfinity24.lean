import Q484.CrystalFull.TransportGraphCoprime
import Q484.CrystalFull.TransportIntegralGlueInfinity

namespace Q484.Crystal
set_option maxHeartbeats 3000000

theorem transport_velu_field_infinity24 {K M : Type*} [Field K] [Field M] [Algebra K M]
    (W : WeierstrassCurve K) (f : M →ₐ[K] LaurentSeries K) (x y : M)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (eq : y^2 + algebraMap K M W.a₁*x*y + algebraMap K M W.a₃*y =
      x^3 + algebraMap K M W.a₂*x^2 + algebraMap K M W.a₄*x + algebraMap K M W.a₆)
    (c : K) (p q : M) (e : M) (he : e ∈ Algebra.adjoin K ({x,y} : Set M))
    (ne : e ≠ 0) (hu : e*(p/q) ∈ Algebra.adjoin K ({x,y} : Set M))
    (hw : e*q⁻¹ ∈ Algebra.adjoin K ({x,y} : Set M))
    (ou : 0 ≤ (f (p/q)).order) (ow : 0 ≤ (f q⁻¹).order) :
    let t := y - algebraMap K M c
    let S := Algebra.adjoin K ({x/t,t⁻¹} : Set M)
    ∃ v : S, (1+v.val*t⁻¹)*(p/q) ∈ S ∧ (1+v.val*t⁻¹)*q⁻¹ ∈ S := by
  intro t S
  obtain ⟨n,hb,_,hn,hclear⟩ := transport_shift_infinity W f x y ox oy eq e he ne c
  let b := e^3/t^n
  obtain ⟨a,r,hr⟩ := (transport_graph_coprime W f x y ox oy eq c b hn).2 hb
  have h : a.val*t⁻¹ + r.val*b = 1 := congrArg Subtype.val hr
  have h' : 1+(-a:S).val*t⁻¹ = r.val*b := by
    change 1 + -a.val*t⁻¹ = r.val*b
    linear_combination -h
  refine ⟨-a,?_⟩
  rw [h',mul_assoc,mul_assoc r.val b]
  exact ⟨S.mul_mem r.property (hclear _ hu ou),S.mul_mem r.property (hclear _ hw ow)⟩

theorem transport_velu_integral_infinity24 {O K k M : Type*}
    [CommRing O] [IsDomain O] [Field K] [IsAlgClosed K] [Field k] [IsAlgClosed k]
    [Field M] [Algebra O M] [Algebra K M] [Algebra O K] [IsFractionRing O K]
    (tower : ∀ a : O, algebraMap O M a = algebraMap K M (algebraMap O K a))
    (ρ : O →+* k) (sur : Function.Surjective ρ)
    (rank : ∀ a : O, a ≠ 0 → ∀ b : O, ρ b = 0 → ∃ n : ℕ, a ∣ b^n)
    (x y p q : M) :
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    let T := Algebra.adjoin K ({x/y,y⁻¹} : Set M)
    let Z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
    (∃ v : T, (1+v.val*y⁻¹)*(p/q) ∈ T ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ T) →
    (∀ v : S →+* k, (∀ a, v (algebraMap O S a) = ρ a) → v Z = 0 →
      ∃ d : S, v d ≠ 0 ∧ d.val*(p/q) ∈ S ∧ d.val*q⁻¹ ∈ S) →
    ∃ v : S, (1+v.val*y⁻¹)*(p/q) ∈ S ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ S := by
  classical
  intro S T Z fieldDen special
  haveI : Algebra.FiniteType O S := (Subalgebra.fg_iff_finiteType S).mp ⟨{x/y,y⁻¹},by simp [S]⟩
  have generic (v : S →+* K) (hv : ∀ a, v (algebraMap O S a) = algebraMap O K a)
      (hz : v Z = 0) : ∃ d : S, v d ≠ 0 ∧ d.val*(p/q) ∈ S ∧ d.val*q⁻¹ ∈ S := by
    have const (a : O) : TransportAt v (algebraMap K M (algebraMap O K a)) (algebraMap O K a) := by
      rw [← tower,← hv]
      exact TransportAt.of_mem v (algebraMap O S a)
    have reg (z : M) (hz' : z ∈ T) : ∃ w, TransportAt v z w := by
      induction hz' using Algebra.adjoin_induction with
      | mem a ha => exact ⟨_,TransportAt.of_mem v (⟨a,Algebra.subset_adjoin ha⟩ : S)⟩
      | algebraMap a =>
        obtain ⟨m,d,hd,e⟩ := IsFractionRing.div_surjective O a
        have hn := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr
          (nonZeroDivisors.ne_zero hd)
        rw [← e,map_div₀]
        exact ⟨_,(const m).div (const d) hn⟩
      | add a b _ _ ha hb =>
        obtain ⟨u,hu⟩ := ha
        obtain ⟨w,hw⟩ := hb
        exact ⟨_,hu.add hw⟩
      | mul a b _ _ ha hb =>
        obtain ⟨u,hu⟩ := ha
        obtain ⟨w,hw⟩ := hb
        exact ⟨_,hu.mul hw⟩
    obtain ⟨r,hu,hw⟩ := fieldDen
    obtain ⟨a,ha⟩ := reg _ r.property
    obtain ⟨b,hb⟩ := reg _ hu
    obtain ⟨c,hc⟩ := reg _ hw
    have unit : TransportAt v (1+r.val*y⁻¹) 1 := by
      have h := (TransportAt.of_mem v 1).add (ha.mul (TransportAt.of_mem v Z))
      rw [map_one,hz,mul_zero,add_zero] at h
      exact h
    have h := (unit.inv one_ne_zero).mul hb
    have g := (unit.inv one_ne_zero).mul hc
    rw [inv_mul_cancel_left₀ (unit.ne one_ne_zero)] at h g
    exact h.pair g
  obtain ⟨b,e,hb,hu,hw,_⟩ := transport_integral_glue_points S Z (p/q) q⁻¹ 0 0
    (K:=K) ρ sur rank
    (fun v hv => by
      by_cases h : v Z = 0
      · exact Or.inl (generic v hv h)
      · exact Or.inr ⟨h,1,by simp⟩)
    (fun v hv => by
      by_cases h : v Z = 0
      · exact Or.inl (special v hv h)
      · exact Or.inr ⟨h,1,by simp⟩)
  refine ⟨-e,?_⟩
  have t : b.val = 1 + (-e:S).val*y⁻¹ := by
    have e' : b.val + y⁻¹*e.val = 1 := congrArg Subtype.val hb
    change b.val = 1 + -e.val*y⁻¹
    linear_combination e'
  rw [← t]
  exact ⟨hu,hw⟩

#print axioms transport_velu_field_infinity24
#print axioms transport_velu_integral_infinity24
end Q484.Crystal

