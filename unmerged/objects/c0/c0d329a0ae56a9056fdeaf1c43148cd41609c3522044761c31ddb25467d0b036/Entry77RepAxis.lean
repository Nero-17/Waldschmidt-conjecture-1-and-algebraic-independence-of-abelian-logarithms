import Q484.Katz.Entry77Rep
namespace Q484.Katz
open Q484.HeightFull Q484.JointCrystal WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.Readout
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
    [GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)] [IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)]
    [Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom] [GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom]


theorem entry77RepAxis [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [DecidableEq D] [((markedShort g₂ g₃).baseChange D).IsElliptic]
    [(((markedShort g₂ g₃).baseChange D).baseChange ℂ).IsElliptic] :
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    ∀ (_ : Q484.Rank.BostDimension A)
      (input : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
        VectorArchInput (A:=A) e (markedShort g₂ g₃))
      (r : VectorArchInput (A:=A) e (markedShort g₂ g₃)),
      (∀ z, r.S z ≠ 0 → HasDerivAt (fun w => deriv r.S w / r.S w)
        (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) →
      ∃ M : ManyNodeVectorModel K,
        M.A = A ∧ Set.range M.e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) ∧
        M.E.universal ∧ M.E.degree = 1 ∧
        Nonempty (∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M.E M.e M.s M.c g₂) ∧
      ∃ data : MarkedArchClassical M.E M.e M.s M.c g₂,
        Function.Injective data.Λ ∧ 0 < (data.periods.a / data.periods.b).im ∧ data.X = FW.wp data.periods ∧
        (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧
      ∃ (b : M.A.pointsOver D ≃+ ((markedShort g₂ g₃).baseChange D).Point)
        (c : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange D).baseChange ℂ).Point)
        (v : ℂ →+ (((markedShort g₂ g₃).baseChange D).baseChange ℂ).Point),
        (∀ z, data.S z ≠ 0 → ∃ h, v z = .some (data.X z) (data.Y z/2) h) ∧
        (∀ z, v z = 0 ↔ ∃ a, data.Λ a = z) ∧ Function.Surjective v ∧
        VectorCubicRep M.e b ∧ VectorCubicRep M.e c ∧
        (∀ y : M.A.pointsOver D, complexPointEmbedding (markedShort g₂ g₃) D (b y) =
          c (restrictPoints M.A.variety (changeArrow (IsScalarTower.toAlgHom K D ℂ)) y)) ∧
        (letI := weierstrassAction (markedShort g₂ g₃) D
         ∀ (g : D ≃ₐ[K] D) y, b (g • y) = g • b y) ∧
        ∀ z x y h, b z = .some x y h →
          ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1] := by
  intro A e classification input r norm
  obtain ⟨cl,he,all⟩ := vectorArchAll g₂ g₃
  letI : IsClosedImmersion e := cl
  obtain ⟨E,univ,deg,model,s,c,k,hs,hc,readout,⟨family⟩⟩ := all classification input
  let M : ManyNodeVectorModel K := ⟨A,E,e,cl,he,s,hs,k,c k,hc,_,model⟩
  have image := (vectorCubicClosed (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆).2.2.1
  obtain ⟨data,orient,wp,_,_,_,hz,_,u,_,aff,zeros,ker,sur,_⟩ :=
    markedArchOrientedShared E e he s deg c k hc readout g₂ g₃ image r norm
  let move := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
  let back := (markedTransport (markedComplexCurve (F:=D) g₂ g₃)).symm
  let proj := move.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
  have spec := markedArchUni g₂ g₃ proj aff zeros ker sur D
  have inj := (rankArchLattice data).1
  obtain ⟨b,cc,rep⟩ := entry77Rep (A:=A) (L:=D) e (markedShort g₂ g₃) he image rfl rfl rfl
    r (back.toAddMonoidHom.comp proj) data.Λ spec.2.2.2.1 inj spec.2.2.1
  exact ⟨M,rfl,image,univ,deg,⟨fun σ => family σ.toRingHom⟩,data,inj,orient,wp,hz,b,cc,
    back.toAddMonoidHom.comp proj,spec.1,spec.2.2.1,spec.2.2.2.1,rep⟩
#print axioms entry77RepAxis
end Q484.Katz
