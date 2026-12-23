import JMapSevenN7FullOverlapMap
import JPackSevenNormalizedOverlap

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 8192

private theorem overlapEndId {O I : Type} [CommRing O] (C : Ideal (MvPolynomial I O))
    (t : MvPolynomial I O ⧸ C) (E : Localization.Away t →+* Localization.Away t) :
    let m := algebraMap (MvPolynomial I O ⧸ C) (Localization.Away t)
    (∀ a, E (m (Ideal.Quotient.mk C (MvPolynomial.C a))) = m (Ideal.Quotient.mk C (MvPolynomial.C a))) →
    (∀ k, E (m (Ideal.Quotient.mk C (MvPolynomial.X k))) = m (Ideal.Quotient.mk C (MvPolynomial.X k))) →
    E = RingHom.id _ := by
  intro m hc hz
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  have eq : (E.comp m).comp (Ideal.Quotient.mk C) = m.comp (Ideal.Quotient.mk C) :=
    MvPolynomial.ringHom_ext hc hz
  apply RingHom.ext
  intro a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun eq q

private theorem overlapSatLe {S R : Type} [CommRing S] [CommRing R]
    (t : R) (θ : S →+* Localization.Away t) (π z : S) (p x : R)
    (u : Localization.Away t) :
    let m := algebraMap R (Localization.Away t)
    m t * u = 1 → θ π = m p → θ z = m x * u →
    Ideal.map θ (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) ≤
      Ideal.map m (JPGeoSatIdeal p (Ideal.span (Set.range (fun _ : Unit => x)))) := by
  intro m hu hp hx
  let w : (Localization.Away t)ˣ := ⟨u,m t,(mul_comm _ _).trans hu,hu⟩
  have h : Ideal.map θ (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) ≤
      JPGeoSatIdeal (θ π) (Ideal.span (Set.range (fun _ : Unit => θ z))) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    obtain ⟨n,hn⟩ := ha
    rw [Ideal.mem_comap]
    refine ⟨n,?_⟩
    rw [← map_pow,← map_mul]
    have ht := Ideal.mem_map_of_mem θ hn
    rw [Ideal.map_span,← Set.range_comp] at ht
    exact ht
  rw [hp,hx] at h
  exact h.trans_eq ((n7_unit_hyperplane (m p) (m x) w).trans (n7_overlap_hyperplane p x t).symm)


private def overlapTransition {O I : Type} [CommRing O]
    (C : I → Ideal (MvPolynomial I O)) (π : O) (j r : I) : Prop :=
    let R := fun i => MvPolynomial I O ⧸ C i
    let z := fun i k => Ideal.Quotient.mk (C i) (MvPolynomial.X k)
    let c := fun i => (Ideal.Quotient.mk (C i)).comp MvPolynomial.C
    let m := algebraMap (R j) (Localization.Away (z j r))
    ∃ (u : Localization.Away (z j r)) (θ : R r →+* Localization.Away (z j r)),
      m (z j r) * u = 1 ∧ (∀ k, θ (z r k) = m (z j k) * u) ∧
      θ.comp (c r) = m.comp (c j) ∧ θ (c r π) = m (c j π)

/-- The two localizations use the scalar maps induced by the original polynomial coefficients. -/
def N7FullOverlapAgreement {O I : Type} [CommRing O]
    (C : I → Ideal (MvPolynomial I O)) (π : O) (j r i : I) : Prop :=
    let R := fun i => MvPolynomial I O ⧸ C i
    let z := fun i k => Ideal.Quotient.mk (C i) (MvPolynomial.X k)
    let c := fun i => (Ideal.Quotient.mk (C i)).comp MvPolynomial.C
    let m := algebraMap (R j) (Localization.Away (z j r))
    let n := algebraMap (R r) (Localization.Away (z r j))
    let H := fun l => JPGeoSatIdeal (c l π) (Ideal.span (Set.range (fun _ : Unit => z l i)))
    letI := (m.comp (c j)).toAlgebra
    letI := (n.comp (c r)).toAlgebra
    ∃ (u : Localization.Away (z j r)) (v : Localization.Away (z r j))
      (θ : R r →+* Localization.Away (z j r)) (φ : R j →+* Localization.Away (z r j))
      (e : Localization.Away (z r j) ≃ₐ[O] Localization.Away (z j r)),
      m (z j r) * u = 1 ∧ n (z r j) * v = 1 ∧
      (∀ k, θ (z r k) = m (z j k) * u) ∧ (∀ k, φ (z j k) = n (z r k) * v) ∧
      (∀ a, e (n a) = θ a) ∧ (∀ a, e.symm (m a) = φ a) ∧
      (∀ a, e.symm (e a) = a) ∧ (∀ a, e (e.symm a) = a) ∧
      Ideal.map θ (H r) = Ideal.map m (H j) ∧
      Ideal.map e.toAlgHom.toRingHom (Ideal.map n (H r)) = Ideal.map m (H j)

-- Only one denominator is involved in extending a transition.
private theorem extendOverlap7 {R A : Type} [CommRing R] [CommRing A]
    (t : R) (θ : R →+* A) (u x : A) (h : θ t = u) (hu : x * u = 1) :
    let m := algebraMap R (Localization.Away t)
    ∃ F : Localization.Away t →+* A, (∀ a, F (m a) = θ a) ∧
      ∀ v, m t * v = 1 → F v = x := by
  intro m
  have unit : IsUnit (θ t) := ⟨⟨u,x,(mul_comm _ _).trans hu,hu⟩,h.symm⟩
  let F : Localization.Away t →+* A := IsLocalization.Away.lift (g := θ) t unit
  have lift (a : R) : F (m a) = θ a :=
    IsLocalization.Away.lift_eq (S := Localization.Away t) (g := θ) t unit a
  refine ⟨F,lift,?_⟩
  intro v hv
  have hv' : u * F v = 1 := by rw [← h,← lift,← map_mul,hv,map_one]
  exact (left_inv_eq_right_inv hu hv').symm

-- Keep both coefficient and coordinate calculations over abstract rings.
private theorem overlapComposite7 {I O R S A B : Type}
    [CommRing O] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (m : R →+* A) (n : S →+* B) (c : O →+* R) (d : O →+* S)
    (z : I → R) (w : I → S) (u x : A) (v : B)
    (F : B →+* A) (G : A →+* B)
    (extn : ∀ H : A →+* A, (∀ a, H (m (c a)) = m (c a)) →
      (∀ k, H (m (z k)) = m (z k)) → H = RingHom.id _)
    (hc : ∀ a, F (n (d a)) = m (c a)) (hd : ∀ a, G (m (c a)) = n (d a))
    (hz : ∀ k, F (n (w k)) = m (z k) * u)
    (hw : ∀ k, G (m (z k)) = n (w k) * v)
    (inv : F v = x) (hu : x * u = 1) : F.comp G = RingHom.id _ := by
  apply extn
  · intro a
    exact (congrArg F (hd a)).trans (hc a)
  · intro k
    rw [RingHom.comp_apply,hw,map_mul,hz,inv,mul_assoc,mul_comm u,hu,mul_one]

private theorem overlapImages7 {R S A B : Type}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (m : R →+* A) (n : S →+* B) (θ : S →+* A) (φ : R →+* B)
    (J : Ideal R) (H : Ideal S) (F : B →+* A) (G : A →+* B)
    (fg : F.comp G = RingHom.id _) (fn : ∀ a, F (n a) = θ a)
    (gm : ∀ a, G (m a) = φ a)
    (le : Ideal.map θ H ≤ Ideal.map m J) (rev : Ideal.map φ J ≤ Ideal.map n H) :
    Ideal.map θ H = Ideal.map m J ∧
    Ideal.map F (Ideal.map n H) = Ideal.map m J := by
  have fφ : F.comp φ = m := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,← gm]
    exact DFunLike.congr_fun fg (m a)
  have fθ : F.comp n = θ := RingHom.ext fn
  have h := Ideal.map_mono (f := F) rev
  rw [Ideal.map_map,Ideal.map_map,fφ,fθ] at h
  have eq := le_antisymm le h
  exact ⟨eq,by rw [Ideal.map_map,fθ,eq]⟩

private theorem overlapAssemble7 {O A B R S : Type}
    [CommRing O] [CommRing A] [CommRing B] [CommRing R] [CommRing S]
    [Algebra O A] [Algebra O B] (F : B →+* A) (G : A →+* B)
    (m : R →+* A) (n : S →+* B) (θ : S →+* A) (φ : R →+* B)
    (J : Ideal R) (H : Ideal S)
    (fg : F.comp G = RingHom.id _) (gf : G.comp F = RingHom.id _)
    (hc : ∀ a, F (algebraMap O B a) = algebraMap O A a)
    (fn : ∀ a, F (n a) = θ a) (gm : ∀ a, G (m a) = φ a)
    (le : Ideal.map θ H ≤ Ideal.map m J) (rev : Ideal.map φ J ≤ Ideal.map n H) :
    ∃ e : B ≃ₐ[O] A,
      (∀ a, e (n a) = θ a) ∧ (∀ a, e.symm (m a) = φ a) ∧
      (∀ a, e.symm (e a) = a) ∧ (∀ a, e (e.symm a) = a) ∧
      Ideal.map θ H = Ideal.map m J ∧
      Ideal.map e.toAlgHom.toRingHom (Ideal.map n H) = Ideal.map m J := by
  let e : B ≃ₐ[O] A := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom F G fg gf) hc
  exact ⟨e,fn,gm,e.symm_apply_apply,e.apply_symm_apply,
    overlapImages7 m n θ φ J H F G fg fn gm le rev⟩

private theorem overlapFromTransitions {O I : Type} [CommRing O]
    (C : I → Ideal (MvPolynomial I O)) (π : O) (j r i : I)
    (diag : ∀ l, Ideal.Quotient.mk (C l) (MvPolynomial.X l) = 1)
    (forward : overlapTransition C π j r) (backwardMap : overlapTransition C π r j) :
    N7FullOverlapAgreement C π j r i := by
  unfold N7FullOverlapAgreement
  intro R z c m n H
  letI : Algebra O (Localization.Away (z j r)) := (m.comp (c j)).toAlgebra
  letI : Algebra O (Localization.Away (z r j)) := (n.comp (c r)).toAlgebra
  have hz (l : I) : z l l = 1 := diag l
  obtain ⟨u,θ,hu,ht,hc,hp⟩ := forward
  obtain ⟨v,φ,hv,hs,hd,hq⟩ := backwardMap
  change ∀ k, θ (z r k) = m (z j k) * u at ht
  change ∀ k, φ (z j k) = n (z r k) * v at hs
  change m (z j r) * u = 1 at hu
  change n (z r j) * v = 1 at hv
  obtain ⟨F,fn,finv⟩ := extendOverlap7 (z r j) θ u (m (z j r))
    (by rw [ht,hz,map_one,one_mul]) hu
  obtain ⟨G,gm,ginv⟩ := extendOverlap7 (z j r) φ v (n (z r j))
    (by rw [hs,hz,map_one,one_mul]) hv
  have fc (a : O) : F (n (c r a)) = m (c j a) :=
    (fn _).trans (DFunLike.congr_fun hc a)
  have gc (a : O) : G (m (c j a)) = n (c r a) :=
    (gm _).trans (DFunLike.congr_fun hd a)
  have fz (k : I) : F (n (z r k)) = m (z j k) * u := (fn _).trans (ht k)
  have gz (k : I) : G (m (z j k)) = n (z r k) * v := (gm _).trans (hs k)
  have fg := overlapComposite7 m n (c j) (c r) (z j) (z r) u (m (z j r)) v F G
    (overlapEndId (C j) (z j r)) fc gc fz gz (finv v hv) hu
  have gf := overlapComposite7 n m (c r) (c j) (z r) (z j) v (n (z r j)) u G F
    (overlapEndId (C r) (z r j)) gc fc gz fz (ginv u hu) hv
  obtain ⟨e,he⟩ := overlapAssemble7 (O := O) F G m n θ φ (H j) (H r) fg gf fc fn gm
    (overlapSatLe (z j r) θ (c r π) (z r i) (c j π) (z j i) u hu hp (ht i))
    (overlapSatLe (z r j) φ (c j π) (z j i) (c r π) (z r i) v hv hq (hs i))
  exact ⟨u,v,θ,φ,e,hu,hv,ht,hs,he⟩

private theorem overlapDiagonal {O I E : Type} [CommRing O] [Field E] (coeffMap : O →+* E)
    (T : I → Set (I → E)) (h : ∀ l, ∀ v : T l, v.val l = 1) (l : I) :
    let C := ⨅ v : T l, RingHom.ker (n7_chart_map coeffMap v.val)
    Ideal.Quotient.mk C (MvPolynomial.X l) = 1 := by
  intro C
  refine Eq.trans ?_ (Ideal.Quotient.mk C).map_one
  apply Ideal.Quotient.eq.mpr
  unfold C
  apply Ideal.mem_iInf.mpr
  intro x
  apply RingHom.mem_ker.mpr
  simp [n7_chart_map,h l x]

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7FullOverlapEquiv {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j r i : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := fun i : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) i),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) i h k}
    let C := fun i : I => ⨅ v : T i, RingHom.ker (n7_chart_map coeffMap v.val)
    N7FullOverlapAgreement C π j r i := by
  intro O coeffMap T C
  have self (l : I) (x : T l) : x.val l = 1 := by
    obtain ⟨Q,hq,hx⟩ := x.property
    exact (hx l).trans (affineCoord_self _ l hq)
  exact overlapFromTransitions C π j r i (overlapDiagonal coeffMap T self)
    (n7FullOverlapMap M π A f hproj j r) (n7FullOverlapMap M π A f hproj r j)

#print axioms n7FullOverlapEquiv
end
end Q484.PackSeven
