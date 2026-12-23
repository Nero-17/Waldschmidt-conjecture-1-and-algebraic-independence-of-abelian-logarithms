import JMapSevenN7FullOverlapMap

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 8192

section Diagram
variable {O I : Type} [CommRing O] (R : I → Type) [∀ i, CommRing (R i)]
    (z : ∀ i, I → R i) (c : ∀ i, O →+* R i) (π : O)

def N7PairOver (i j : I) : Prop :=
  let m := algebraMap (R i) (Localization.Away (z i j))
  ∃ (u : Localization.Away (z i j))
    (θ : R j →+* Localization.Away (z i j)),
    m (z i j) * u = 1 ∧
    (∀ k, θ (z j k) = m (z i k) * u) ∧
    θ.comp (c j) = m.comp (c i) ∧ θ (c j π) = m (c i π)

/-- The arrow factors through the actual pairwise localization. -/
def N7ArrowOver {B : Type} [CommRing B] (i j : I)
    (b : R i →+* B) (a : R j →+* B) : Prop :=
  let m := algebraMap (R i) (Localization.Away (z i j))
  (∃ (u : Localization.Away (z i j))
      (θ : R j →+* Localization.Away (z i j))
      (l : Localization.Away (z i j) →+* B),
      m (z i j) * u = 1 ∧
      (∀ k, θ (z j k) = m (z i k) * u) ∧
      θ.comp (c j) = m.comp (c i) ∧ θ (c j π) = m (c i π) ∧
      l.comp m = b ∧ a = l.comp θ) ∧
  (∀ k, a (z j k) * b (z i j) = b (z i k)) ∧
  a.comp (c j) = b.comp (c i) ∧ a (c j π) = b (c i π)

private theorem n7MakeArrow {B : Type} [CommRing B] (i j : I)
    (b : R i →+* B) (h : IsUnit (b (z i j)))
    (pair : N7PairOver R z c π i j) :
    ∃ a : R j →+* B, N7ArrowOver R z c π i j b a := by
  let m := algebraMap (R i) (Localization.Away (z i j))
  obtain ⟨u,θ,hu,hz,hc,hπ⟩ := pair
  change m (z i j) * u = 1 at hu
  change ∀ k, θ (z j k) = m (z i k) * u at hz
  let l : Localization.Away (z i j) →+* B := IsLocalization.Away.lift (S := Localization.Away (z i j)) (g := b) (z i j) h
  have hl (x) : l (m x) = b x := IsLocalization.Away.lift_eq (S := Localization.Away (z i j)) (g := b) (z i j) h x
  have left : l.comp m = b := IsLocalization.Away.lift_comp (S := Localization.Away (z i j)) (g := b) (z i j) h
  refine ⟨l.comp θ,⟨u,θ,l,hu,hz,hc,hπ,left,rfl⟩,?_,?_,?_⟩
  · intro k
    have inv : b (z i j) * l u = 1 := by
      rw [← hl, ← map_mul, hu, map_one]
    change l (θ (z j k)) * b (z i j) = _
    rw [hz,map_mul,hl,mul_assoc,mul_comm (l u),inv,mul_one]
  · apply RingHom.ext
    intro x
    have hcx : θ (c j x) = m (c i x) := DFunLike.congr_fun hc x
    exact (congrArg l hcx).trans (hl _)
  · exact (congrArg l hπ).trans (hl _)

def N7TriangleOver {B : Type} [CommRing B] (j r s : I) (βj : R j →+* B) : Prop :=
  let d := z s j * z s r
  let m := algebraMap (R s) (Localization.Away d)
  ∃ (βr : R r →+* B) (direct via : R s →+* B),
    N7ArrowOver R z c π j r βj βr ∧
    N7ArrowOver R z c π j s βj direct ∧
    N7ArrowOver R z c π r s βr via ∧
    via = direct ∧ IsUnit (direct d) ∧ IsUnit (via d) ∧
    ∃ (direct' via' : Localization.Away d →+* B),
      direct'.comp m = direct ∧ via'.comp m = via ∧ via' = direct'

private theorem n7GlueOver {B : Type} [CommRing B] (j r s : I) (βj : R j →+* B)
    (both : IsUnit (βj (z j r) * βj (z j s))) (jj : z j j = 1)
    (jr : N7PairOver R z c π j r) (js : N7PairOver R z c π j s)
    (rs : N7PairOver R z c π r s)
    (separate : ∀ a b : R s →+* B, a.comp (c s) = b.comp (c s) →
      (∀ k, a (z s k) = b (z s k)) → a = b) :
    N7TriangleOver R z c π j r s βj := by
  let d := z s j * z s r
  let m := algebraMap (R s) (Localization.Away d)
  have ur := isUnit_of_mul_isUnit_left both
  have us := isUnit_of_mul_isUnit_right both
  obtain ⟨βr,hr⟩ := n7MakeArrow R z c π j r βj ur jr
  obtain ⟨direct,hs⟩ := n7MakeArrow R z c π j s βj us js
  have urs : IsUnit (βr (z r s)) :=
    isUnit_of_mul_isUnit_left (show IsUnit (βr (z r s) * βj (z j r)) by
      rw [hr.2.1 s]; exact us)
  obtain ⟨via,hv⟩ := n7MakeArrow R z c π r s βr urs rs
  have same : via = direct := by
    apply separate
    · exact (hv.2.2.1.trans hr.2.2.1).trans hs.2.2.1.symm
    · intro k
      apply us.mul_right_cancel
      calc
        _ = via (z s k) * (βr (z r s) * βj (z j r)) :=
          congrArg (fun t => via (z s k) * t) (hr.2.1 s).symm
        _ = (via (z s k) * βr (z r s)) * βj (z j r) := (mul_assoc _ _ _).symm
        _ = βr (z r k) * βj (z j r) := congrArg (fun t => t * βj (z j r)) (hv.2.1 k)
        _ = βj (z j k) := hr.2.1 k
        _ = direct (z s k) * βj (z j s) := (hs.2.1 k).symm
  have unit (k) (hk : IsUnit (βj (z j k))) : IsUnit (direct (z s k)) :=
    isUnit_of_mul_isUnit_left (show IsUnit (direct (z s k) * βj (z j s)) by
      rw [hs.2.1 k]; exact hk)
  have ud : IsUnit (direct d) := by
    unfold d
    rw [map_mul]
    exact (unit j (by rw [jj,map_one]; exact isUnit_one)).mul (unit r ur)
  have uv : IsUnit (via d) := by rw [same]; exact ud
  let direct' : Localization.Away d →+* B := IsLocalization.Away.lift (S := Localization.Away d) (g := direct) d ud
  let via' : Localization.Away d →+* B := IsLocalization.Away.lift (S := Localization.Away d) (g := via) d uv
  have ed : direct'.comp m = direct :=
    IsLocalization.Away.lift_comp (S := Localization.Away d) (g := direct) d ud
  have ev : via'.comp m = via :=
    IsLocalization.Away.lift_comp (S := Localization.Away d) (g := via) d uv
  refine ⟨βr,direct,via,hr,hs,hv,same,ud,uv,direct',via',ed,ev,?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  exact (ev.trans same).trans ed.symm
end Diagram

set_option backward.isDefEq.respectTransparency false
section Rings
variable {O I : Type} [CommRing O] (C : I → Ideal (MvPolynomial I O))
    (π : O)

abbrev n7TRing (i : I) := MvPolynomial I O ⧸ C i
def n7TZ (i k : I) : n7TRing C i := Ideal.Quotient.mk (C i) (MvPolynomial.X k)
def n7TC (i : I) : O →+* n7TRing C i :=
  (Ideal.Quotient.mk (C i)).comp MvPolynomial.C

abbrev N7PairData := N7PairOver (n7TRing C) (n7TZ C) (n7TC C) π
abbrev N7TripleArrow {B : Type} [CommRing B] :=
  N7ArrowOver (n7TRing C) (n7TZ C) (n7TC C) π (B := B)

private theorem n7TRingExt {B : Type} [CommRing B] (s : I)
    (a b : n7TRing C s →+* B) (hc : a.comp (n7TC C s) = b.comp (n7TC C s))
    (hz : ∀ k, a (n7TZ C s k) = b (n7TZ C s k)) : a = b := by
  have h : a.comp (Ideal.Quotient.mk (C s)) = b.comp (Ideal.Quotient.mk (C s)) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      exact DFunLike.congr_fun hc x
    · exact hz
  apply RingHom.ext
  intro x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun h q

def N7FullTriangle (j r s : I) : Prop :=
  let B := Localization.Away (n7TZ C j r * n7TZ C j s)
  let βj := algebraMap (n7TRing C j) B
  N7TriangleOver (n7TRing C) (n7TZ C) (n7TC C) π j r s βj

private theorem n7GlueTriangle (j r s : I) (jj : n7TZ C j j = 1)
    (jr : N7PairData C π j r) (js : N7PairData C π j s) (rs : N7PairData C π r s) :
    N7FullTriangle C π j r s := by
  let B := Localization.Away (n7TZ C j r * n7TZ C j s)
  let βj := algebraMap (n7TRing C j) B
  have both : IsUnit (βj (n7TZ C j r) * βj (n7TZ C j s)) := by
    rw [← map_mul]
    exact IsLocalization.map_units B
      (⟨n7TZ C j r * n7TZ C j s,1,pow_one _⟩ : Submonoid.powers (n7TZ C j r * n7TZ C j s))
  exact n7GlueOver (n7TRing C) (n7TZ C) (n7TC C) π j r s βj both jj jr js rs
    (n7TRingExt C s)
private theorem n7TripleDiagonal {E : Type} [Field E] (coeffMap : O →+* E)
    (T : I → Set (I → E)) (j : I) (hj : ∀ v : T j, v.val j = 1) :
    let K := fun i : I => ⨅ v : T i, RingHom.ker (n7_chart_map coeffMap v.val)
    n7TZ K j j = 1 := by
  intro K
  unfold n7TZ
  refine Eq.trans ?_ (Ideal.Quotient.mk (K j)).map_one
  apply Ideal.Quotient.eq.mpr
  unfold K
  apply Ideal.mem_iInf.mpr
  intro v
  apply RingHom.mem_ker.mpr
  simp [n7_chart_map,hj v]
end Rings

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7FullTripleOverlap {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j r s : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := fun i : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) i),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) i h k}
    let C := fun i : I => ⨅ v : T i, RingHom.ker (n7_chart_map coeffMap v.val)
    N7FullTriangle C π j r s := by
  intro O coeffMap T C
  have jj : n7TZ C j j = 1 := by
    apply n7TripleDiagonal coeffMap T j
    intro v
    obtain ⟨Q,hj,hv⟩ := v.property
    exact (hv j).trans (affineCoord_self _ j hj)
  have jr : N7PairData C π j r := n7FullOverlapMap M π A f hproj j r
  have js : N7PairData C π j s := n7FullOverlapMap M π A f hproj j s
  have rs : N7PairData C π r s := n7FullOverlapMap M π A f hproj r s
  exact n7GlueTriangle C π j r s jj jr js rs

#print axioms n7FullTripleOverlap
end
end Q484.PackSeven
