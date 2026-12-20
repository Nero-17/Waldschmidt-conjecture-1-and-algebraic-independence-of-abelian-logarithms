import Q484.Crystal.ExceptionDeuringRealInfOriginN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G

variable (Z : WeierstrassCurve.Affine R)
local notation "N" => WeierstrassCurve.Affine.FunctionField (Z.map (algebraMap R K))
local notation "X₂" => traceGenericX (Z.map (algebraMap R K))
local notation "Y₂" => traceGenericY (Z.map (algebraMap R K))

theorem firstDeuringRealInfSpecialN7 (hy : Y₀ ≠ 0) (hy₂ : Y₂ ≠ 0) (m : N →ₐ[K] M)
    {d₀ e₀ b₀ : M} {n : ℕ}
    (given : TransportReferenceIntegral R X₀ Y₀ (m X₂) (m Y₂) d₀ e₀ b₀ n) :
    let A := Algebra.adjoin R ({X₀,Y₀} : Set M)
    let S := Algebra.adjoin R ({X₀/Y₀,Y₀⁻¹} : Set M)
    ∃ (i : W.CoordinateRing →ₐ[R] M) (g : pdInfinityRing W →ₐ[R] M)
      (f : pdAffineIntersection W →ₐ[R] M),
      Function.Injective i ∧ Function.Injective g ∧ Function.Injective f ∧
      (∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x) ∧
      (∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x) ∧
      i (traceFrobX W) = X₀ ∧ i (traceFrobY W) = Y₀ ∧
      g (traceFrobT W) = X₀/Y₀ ∧ g (traceFrobZ W) = Y₀⁻¹ ∧ i.range = A ∧ g.range = S ∧
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      g B = b₀ ∧ i E = e₀ ∧ i D = d₀ ∧
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D ∧
      traceTransportOverlapMap W B =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 *
          traceTransportOverlapMap W (traceFrobZ W)^n ∧
    ∀ result : Prop, (∀ {V J U H : Type} [CommRing V] [CommRing J] [CommRing U] [CommRing H]
   [Algebra R V] [Algebra R J] [Algebra R U] [Algebra R H]
   [Algebra W.CoordinateRing J] [Algebra (pdInfinityRing W) J] [Algebra V J]
   [Algebra (pdAffineIntersection W) J] [Algebra (pdInfinityRing W) V]
   [IsScalarTower R V J] [IsScalarTower R W.CoordinateRing J] [IsScalarTower R (pdInfinityRing W) J] [IsScalarTower R (pdAffineIntersection W) J] [IsScalarTower R (pdInfinityRing W) V]
   [IsScalarTower W.CoordinateRing (pdAffineIntersection W) J]
   [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J] [IsScalarTower (pdInfinityRing W) V J]
   [Algebra V H] [Algebra W.CoordinateRing H] [Algebra U H] [Algebra J H] [Algebra W.CoordinateRing U]
   [IsScalarTower R V H] [IsScalarTower R W.CoordinateRing H] [IsScalarTower R U H]
   [IsScalarTower R J H] [IsScalarTower R W.CoordinateRing U]
   [IsScalarTower V J H] [IsScalarTower W.CoordinateRing J H] [IsScalarTower W.CoordinateRing U H]
   [IsLocalization.Away (traceFrobZ W * B) J] [IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) J] [IsLocalization.Away (traceFrobY W * E) J] [IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * E)) H] [IsLocalization.Away B V] [IsLocalization.Away D U] [IsLocalization.Away ((traceFrobY W * E)*D) H]
      (a : Z.CoordinateRing →ₐ[R] U) (b : pdInfinityRing Z →ₐ[R] V)
      (h : pdAffineIntersection Z →ₐ[R] H)
      (ha : ∀ x, h (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = algebraMap U H (a x))
      (hb : ∀ y, h (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) y) = algebraMap V H (b y))
      (j : U →ₐ[R] M), Function.Injective j →
      (∀ x, j (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing N
        ((traceCurveExtension Z K).affine x))) →
      (∀ x, j (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) →
      (∀ {L : Type} [Field L] [Algebra R L],
        ∃ (v : S →ₐ[R] L) (d : S) (s : V →+* L),
          d.val = b₀ ∧ v d ≠ 0 ∧
          (∀ x (r : S), g x = r.val →
            s (algebraMap (pdInfinityRing W) V x) = v r) ∧
          s (algebraMap (pdInfinityRing W) V (traceFrobT W)) = 0 ∧
          s (algebraMap (pdInfinityRing W) V (traceFrobZ W)) = 0 ∧
          s (algebraMap (pdInfinityRing W) V B) ≠ 0 ∧
          ∀ a : pdInfinityRing W, ∃ p : MvPolynomial (Fin 2) R,
            MvPolynomial.eval₂Hom (algebraMap R (pdInfinityRing W))
              ![traceFrobT W,traceFrobZ W] p = a ∧
            s (algebraMap (pdInfinityRing W) V a) =
              MvPolynomial.eval₂Hom (algebraMap R L) ![(0 : L),0] p) →
      (∀ {L : Type} [Field L] [Algebra R L] (v : S →ₐ[R] L)
        (d : S), d.val = b₀ → v d ≠ 0 →
        ∃ s : V →+* L,
          (∀ x (r : S), g x = r.val →
            s (algebraMap (pdInfinityRing W) V x) = v r) ∧
          ∀ x y : S, X₀/Y₀ = x.val → Y₀⁻¹ = y.val →
            ∀ p : MvPolynomial (Fin 2) R,
            s (MvPolynomial.eval₂Hom (algebraMap R V)
              ![algebraMap (pdInfinityRing W) V (traceFrobT W),
                algebraMap (pdInfinityRing W) V (traceFrobZ W)] p) =
            MvPolynomial.eval₂Hom (algebraMap R L) ![v x,v y] p) →
      (∀ {L : Type} [Field L] [Algebra R L] (v : A →ₐ[R] L)
        (d : A), d.val = d₀ → v d ≠ 0 →
        ∃ s : U →+* L,
          (∀ x (r : A), j (algebraMap W.CoordinateRing U x) = r.val →
            s (algebraMap W.CoordinateRing U x) = v r) ∧
          (∀ x y : A, X₀ = x.val → Y₀ = y.val →
            ∀ p : MvPolynomial (Fin 2) R,
            s (MvPolynomial.eval₂Hom (algebraMap R U)
              ![algebraMap W.CoordinateRing U (traceFrobX W),
                algebraMap W.CoordinateRing U (traceFrobY W)] p) =
            MvPolynomial.eval₂Hom (algebraMap R L) ![v x,v y] p) ∧
          ∀ (w : Fin 2 → L) (den num : Fin 2 → A),
          (∀ l, v (den l) ≠ 0) →
          (den 0).val * m X₂ = (num 0).val →
          (den 1).val * m Y₂ = (num 1).val →
          (∀ l, v (den l) * w l = v (num l)) →
          s (a (traceFrobX Z)) = w 0 ∧ s (a (traceFrobY Z)) = w 1) → result) → result := by
  intro A S
  obtain ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,maps⟩ :=
    firstDeuringRealInfinityRepN7 (K:=K) W Z hy hy₂ m given
  refine ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,?_⟩
  intro result use
  apply maps result
  intro V J U H
  intros
  rename_i a b h ha hb j inj hjf hj inf aff
  refine use (V:=V) (J:=J) (U:=U) (H:=H) a b h ha hb j inj hjf hj ?_ inf aff
  intro L _ _
  obtain ⟨r,_,rt,rz,nz,_⟩ := firstDeuringRealInfOriginN7 (L:=L) W B cp V
  have mem : ∀ x, g x ∈ S := by
    intro x
    rw [← (show g.range = S from rg)]
    exact ⟨x,rfl⟩
  let e := g.codRestrict S mem
  have bij : Function.Bijective e := by
    refine ⟨fun x y eq => hg (congrArg Subtype.val eq),?_⟩
    intro y
    have ym : y.val ∈ g.range := by
      rw [show g.range = S from rg]
      exact y.property
    obtain ⟨x,hx'⟩ := ym
    exact ⟨x,Subtype.ext hx'⟩
  let q := AlgEquiv.ofBijective e bij
  let v := r.comp q.symm.toAlgHom
  have vr (x : pdInfinityRing W) : v (e x) = r x :=
    congrArg r (q.symm_apply_apply x)
  have vd : v (e B) ≠ 0 := fun eq => nz ((vr B).symm.trans eq)
  obtain ⟨s,rep,poly⟩ := inf v (e B) hB vd
  have sr (x : pdInfinityRing W) : s (algebraMap (pdInfinityRing W) V x) = r x :=
    (rep x (e x) rfl).trans (vr x)
  refine ⟨v,e B,s,hB,vd,rep,(sr _).trans rt,(sr _).trans rz,
    fun eq => nz ((sr B).symm.trans eq),?_⟩
  have ev := poly (e (traceFrobT W)) (e (traceFrobZ W)) ht.symm hz.symm
  rw [vr,vr,rt,rz] at ev
  exact firstDeuringRealInfReadExistsN7 W s 0 0 ev

#print axioms firstDeuringRealInfSpecialN7
end Q484.Crystal.NeroFirstCopy
