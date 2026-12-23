import JMapSevenN7FullTripleOverlap
import JMapSevenN7FullOverlapEquiv

namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {O I : Type} [CommRing O] (C : I → Ideal (MvPolynomial I O))
    (π : O) {T : Type} [CommRing T]

private theorem n7CancelCoords (j r : I) (b : n7TRing C j →+* T)
    (hb : IsUnit (b (n7TZ C j r))) (a a' : n7TRing C r →+* T)
    (hc : a.comp (n7TC C r) = a'.comp (n7TC C r))
    (hz : ∀ k, a (n7TZ C r k) * b (n7TZ C j r) =
      a' (n7TZ C r k) * b (n7TZ C j r)) : a = a' := by
  have h : a.comp (Ideal.Quotient.mk (C r)) = a'.comp (Ideal.Quotient.mk (C r)) := by
    apply MvPolynomial.ringHom_ext
    · exact fun x => DFunLike.congr_fun hc x
    · exact fun k => hb.mul_right_cancel (hz k)
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun h p

theorem n7ArrowDenominatorUnit {j r : I} {b : n7TRing C j →+* T}
    {a : n7TRing C r →+* T} (ha : N7TripleArrow C π j r b a) :
    IsUnit (b (n7TZ C j r)) := by
  obtain ⟨u,θ,l,hu,_,_,_,hl,_⟩ := ha.1
  rw [← hl,RingHom.comp_apply]
  have unit := IsLocalization.map_units (Localization.Away (n7TZ C j r))
    (⟨n7TZ C j r,1,pow_one _⟩ : Submonoid.powers (n7TZ C j r))
  exact unit.map l

theorem n7OverlapArrowUniqueness {j r : I} {b : n7TRing C j →+* T}
    {a a' : n7TRing C r →+* T} (ha : N7TripleArrow C π j r b a)
    (ha' : N7TripleArrow C π j r b a') : a = a' :=
  n7CancelCoords C j r b (n7ArrowDenominatorUnit C π ha) a a'
    (ha.2.2.1.trans ha'.2.2.1.symm) (fun k => (ha.2.1 k).trans (ha'.2.1 k).symm)

/-- All choices of the forward part of an overlap agreement give the same
pullback. Neither the reverse arrow nor the saturated ideal is needed. -/
def N7AllOverlapPulls (j r : I) (b : n7TRing C j →+* T) (a : n7TRing C r →+* T) : Prop :=
  let m := algebraMap (n7TRing C j) (Localization.Away (n7TZ C j r))
  let n := algebraMap (n7TRing C r) (Localization.Away (n7TZ C r j))
  letI := (m.comp (n7TC C j)).toAlgebra
  letI := (n.comp (n7TC C r)).toAlgebra
  (∃ l : Localization.Away (n7TZ C j r) →+* T, l.comp m = b) ∧
  ∀ (u : Localization.Away (n7TZ C j r))
    (θ : n7TRing C r →+* Localization.Away (n7TZ C j r))
    (e : Localization.Away (n7TZ C r j) ≃ₐ[O] Localization.Away (n7TZ C j r)),
    m (n7TZ C j r) * u = 1 →
    (∀ k, θ (n7TZ C r k) = m (n7TZ C j k) * u) →
    (∀ x, e (n x) = θ x) →
    ∀ l : Localization.Away (n7TZ C j r) →+* T, l.comp m = b →
      l.comp θ = a ∧ l.comp (e.toAlgHom.toRingHom.comp n) = a

theorem n7AllOverlapPulls {j r : I} {b : n7TRing C j →+* T}
    {a : n7TRing C r →+* T} (ha : N7TripleArrow C π j r b a) :
    N7AllOverlapPulls C j r b a := by
  unfold N7AllOverlapPulls
  intro m n
  letI := (m.comp (n7TC C j)).toAlgebra
  letI := (n.comp (n7TC C r)).toAlgebra
  constructor
  · obtain ⟨u,θ,l,_,_,_,_,hl,_⟩ := ha.1
    exact ⟨l,hl⟩
  intro u θ e hu hz he l hl
  have eq : e.toAlgHom.toRingHom.comp n = θ := RingHom.ext he
  have base (x : O) : θ (n7TC C r x) = m (n7TC C j x) :=
    (he _).symm.trans (e.commutes x)
  have left (x : n7TRing C j) : l (m x) = b x := DFunLike.congr_fun hl x
  rw [eq]
  suffices h : l.comp θ = a from ⟨h,h⟩
  apply n7CancelCoords C j r b (n7ArrowDenominatorUnit C π ha)
  · refine Eq.trans ?_ ha.2.2.1.symm
    apply RingHom.ext
    intro x
    exact (congrArg l (base x)).trans (left _)
  · intro k
    have inv : b (n7TZ C j r) * l u = 1 := by
      rw [← left,← map_mul,hu,map_one]
    rw [ha.2.1 k,RingHom.comp_apply,hz,map_mul,left,mul_assoc,mul_comm (l u),inv,mul_one]

theorem n7OverlapAgreementPull {j r : I} {b : n7TRing C j →+* T}
    {a : n7TRing C r →+* T} (ha : N7TripleArrow C π j r b a)
    (i : I) (agreement : N7FullOverlapAgreement C π j r i) :
    let m := algebraMap (n7TRing C j) (Localization.Away (n7TZ C j r))
    ∃ θ : n7TRing C r →+* Localization.Away (n7TZ C j r),
      ∀ l : Localization.Away (n7TZ C j r) →+* T, l.comp m = b → l.comp θ = a := by
  intro m
  obtain ⟨u,v,θ,φ,e,hu,_,hz,_,he,_⟩ := agreement
  exact ⟨θ,fun l hl => ((n7AllOverlapPulls C π ha).2 u θ e hu hz he l hl).1⟩

theorem n7AnyTrianglePulls {j r s : I} {b : n7TRing C j →+* T}
    {a : n7TRing C r →+* T} {direct via : n7TRing C s →+* T}
    (hr : N7TripleArrow C π j r b a) (hd : N7TripleArrow C π j s b direct)
    (hv : N7TripleArrow C π r s a via) :
    N7AllOverlapPulls C j r b a ∧ N7AllOverlapPulls C j s b direct ∧
      N7AllOverlapPulls C r s a via ∧ direct = via := by
  refine ⟨n7AllOverlapPulls C π hr,n7AllOverlapPulls C π hd,n7AllOverlapPulls C π hv,?_⟩
  apply n7CancelCoords C j s b (n7ArrowDenominatorUnit C π hd)
  · exact hd.2.2.1.trans (hv.2.2.1.trans hr.2.2.1).symm
  · intro k
    rw [hd.2.1 k,← hr.2.1 s,← mul_assoc,hv.2.1 k,hr.2.1 k]

theorem n7FullTriangleChoiceIndependent (j r s : I) (tri : N7FullTriangle C π j r s) :
    let B := Localization.Away (n7TZ C j r * n7TZ C j s)
    let b := algebraMap (n7TRing C j) B
    ∃ (a : n7TRing C r →+* B) (direct via : n7TRing C s →+* B),
      N7TripleArrow C π j r b a ∧ N7TripleArrow C π j s b direct ∧
      N7TripleArrow C π r s a via ∧ N7AllOverlapPulls C j r b a ∧
      N7AllOverlapPulls C j s b direct ∧ N7AllOverlapPulls C r s a via ∧
      direct = via := by
  intro B b
  obtain ⟨a,d,v,hr,hd,hv,_⟩ := tri
  exact ⟨a,d,v,hr,hd,hv,n7AnyTrianglePulls C π hr hd hv⟩

#print axioms n7OverlapArrowUniqueness
#print axioms n7OverlapAgreementPull
#print axioms n7AnyTrianglePulls
#print axioms n7FullTriangleChoiceIndependent
end
end Q484.PackSeven
