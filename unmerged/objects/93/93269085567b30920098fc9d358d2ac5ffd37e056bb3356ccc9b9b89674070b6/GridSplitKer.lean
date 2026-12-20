import Q484.HeightFull.GridJointFixed
import Q484.HeightComplex.PoleRootDatumKer
import Q484.HeightComplex.VectorOrbitBase
open Q484.AddSection Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData Q484.HeightFull

open Q484.Height.IntegralTorus
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods Q484.Crystal Q484.Mixed ComplexFactor Q484.FourierCut
noncomputable section
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [CharZero L]
    {I : Type} [LinearOrder I] {n N : ℕ} [NeZero N]
    {G₀ B₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (datum : MarkedProjectionData G₀ B₀ L (upperMarks (I := I)))
local notation "U" => schemePoints G₀ (Over.mk (fieldSpecMap K L))
local notation "H" => schemePoints B₀ (Over.mk (fieldSpecMap K L))
local notation "W" => datum.curve
local notation "basePt" => datum.base
local notation "mark" => datum.marks
local notation "Pt" => Point (datum.curve.baseChange L)
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local notation "Lab" => Labels (upperMarks (I := I))

local notation "G" => Multiplicative (Fin n → ZMod N)

theorem gridSplitKer (E : EllipticChart Lab)
    (f : Col I (PairIndex I) ≃ Fin n) (z t : I → ℂ) (central : PairIndex I → ℂ)
    {g : ℂ → ℂ} (d : SlopeDisc E.S g E.X E.Y E.ζ ⊤)
    (σ : L →ₐ[ℚ] ℂ) :
    letI : Algebra L ℂ := σ.toRingHom.toAlgebra
    ∀ (u : ℂ →+ Point ((datum.curve.baseChange L).baseChange ℂ))
    (aff : ∀ w, E.S w ≠ 0 → ∃ he, u w = Point.some (E.X w) (E.Y w/2) he)
    (zeroes : ∀ w, E.S w = 0 ↔ u w = 0)
    (h₁ : datum.curve.a₁ = 0) (h₂ : datum.curve.a₂ = 0) (h₃ : datum.curve.a₃ = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods E.S Λ quasi)
    (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w) (inj : Function.Injective Λ)

    (q : U) 
    (β : killedBy N H ≃+ ZMod N × ZMod N)
    (φ : H →+ Pt) (hφ : Function.Injective φ) (outside : (0 : H).toMul.left (⊥ : PrimeSpectrum L) ∉ datum.affineOpen)
    (openChart : ∀ v : H, ∀ x y h, φ v = Point.some x y h →
      ∃ hv : v.toMul.left (⊥ : PrimeSpectrum L) ∈ datum.affineOpen,
        Q484.Geometry.sectionValue datum.affineOpen datum.affineX v.toMul.left hv = x ∧
        Q484.Geometry.sectionValue datum.affineOpen datum.affineY v.toMul.left hv = y)
    {C : Type*} [AddCommGroup C] (uniformMap : ℂ →+ C) (per : ∀ a, uniformMap (Λ a) = 0)
    (vec : ZMod N → U → (Bool → Fin 2 → H) → Idx → L)
    (T₀ : ∀ i : I, upperMarks i → Over (Spec (CommRingCat.of K))) [∀ i j, GrpObj (T₀ i j)] [∀ i j, IsCommMonObj (T₀ i j)]
    (πT : ∀ i j, schemePoints (T₀ i j) (Over.mk (fieldSpecMap K L)) →+ schemePoints B₀ (Over.mk (fieldSpecMap K L)))
    (κ : ∀ i j, (πT i j).ker ≃+ Additive Lˣ)
    (incT : ∀ i j, IntegralTorus.schemeTorus K Unit ⟶ T₀ i j)
    (hi : ∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint K L Unit (fun _ => a) ≫ incT i j)
    (lT : ∀ i j, G₀ ⟶ T₀ i j) [∀ i j, IsMonHom (lT i j)]
    (proj : ∀ i j z, πT i j (mapFieldPoints (lT i j) z) = datum.base z i)
    (S : ∀ i j, schemePoints B₀ (Over.mk (fieldSpecMap K L)) → schemePoints (T₀ i j) (Over.mk (fieldSpecMap K L)))
    (hsT : ∀ i j b, πT i j (S i j b) = b)
    (Op : ∀ i : I, upperMarks i → Over (Spec (CommRingCat.of K))) (incl : ∀ i j, Op i j ⟶ B₀) [∀ i j, Mono (incl i j)]
    (s : ∀ i j, Op i j ⟶ T₀ i j)
    (chartT : ∀ i j b, b ≠ 0 → b ≠ datum.marks i j → b ≠ -datum.marks i j →
       ∃ u : (Over.mk (fieldSpecMap K L)) ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ s i j = (S i j b).toMul)
    
    (hp : ∀ i j, u (E.q (.inl i) j) = complexPointEmbedding W L (φ (mark i j)))
    (hq : ∀ i, complexPointEmbedding W L (φ (basePt q i)) = u (z i / N))
    (hβ : ∀ v : ℤ × ℤ, complexPointEmbedding W L
      (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (marks : ∀ i j, φ (MarkedProjection.marks mark i j) ≠ 0)
    (hs : ∀ i j, E.s i j = -2 * E.X (E.q i j) / E.Y (E.q i j))
    (surj : Function.Surjective u)
    (D : SigmaExtension (Point (datum.curve.baseChange L)) L)
    (log : Pt → ℂ) (law : ∀ a, u (log a) = complexPointEmbedding W L a)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply E.S (log a) (log b) (log c))
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hsT,hsT,hsT,sub_self]⟩ = D.μ (φ a) (φ b) (φ (datum.marks i j))),
    let ψ := fun i j => D.sectionLift (φ (datum.marks i j)) (πT i j) (κ i j) (S i j) (hsT i j) φ (hμ i j)
    let tor := hpMarkedTor (R := ZMod N) πT κ S hsT (fun i j => mapFieldPoints (lT i j))
    let liftT : ∀ i j, schemePoints G₀ (Over.mk (fieldSpecMap K L)) →+
        D.Point (φ (MarkedProjection.marks datum.marks i j)) :=
      fun i => match i with
        | .inl a => fun j => (ψ a j).comp (mapFieldPoints (lT a j))
        | .inr _ => fun j => Empty.elim j
    ∀ (w : ∀ i, Lab i → ℂ)
    (hw : ∀ i j, E.q i j = N • w i j)
    (hb : ∀ i : I, ∀ j : upperMarks i, (D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness).value
        (φ (mark i j)) (liftT (.inl i) j q) (z i / N) (E.q (.inl i) j) =
          Complex.exp (centerExtend central (.inl i) j / N - t i / N * E.q (.inl i) j))
    (tin : ∀ x, (∀ i, basePt x i = 0) → (∀ (i : I) (j : upperMarks i), liftT (.inl i) j x = 0) →
      ∃! y, (∀ i, basePt y i = 0) ∧ (∀ (i : I) (j : upperMarks i), liftT (.inl i) j y = 0) ∧ N • y = x)
    (tsur : ∀ (a : I → H) (b : ∀ i j, D.Point (φ (mark i j))),
      (∀ i j, D.model.π (φ (mark i j)) (b i j) = φ (a i)) →
      ∃ x, (∀ i, basePt x i = a i) ∧ ∀ (i : I) (j : upperMarks i), liftT (.inl i) j x = b i j)
    (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (q₀ : ∀ i : I, upperMarks i → Pt)
    (hwq : ∀ i j, complexPointEmbedding W L (q₀ i j) = u (w (.inl i) j))
    [Algebra K ℂ] [IsScalarTower K L ℂ]
    {A₀ : AbelianVariety K} (V₀ : VectorExtension A₀) (deg : V₀.degree = 1)
    (e₀ : A₀.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e₀]
    (s₀ : ∀ k, standardObject A₀ e₀ k ⟶ V₀.total)
    (hs₀ : ∀ k, s₀ k ≫ V₀.projection = standardMap A₀ e₀ k)
    (c : Fin V₀.degree → K) (hc : c ≠ 0) (k : Fin V₀.degree)
    (f₀ : I → (G₀ ⟶ V₀.total)) [∀ i, IsMonHom (f₀ i)]
    (p₀ : B₀ ⟶ A₀.variety) [IsMonHom p₀]
    (hf : ∀ i, f₀ i ≫ V₀.projection = datum.baseMap i ≫ p₀)
    (hp₀ : Function.Injective (mapFieldPoints p₀ : H →+ A₀.pointsOver L))
    (chart₀ : ∀ x : H, x ≠ 0 → (mapFieldPoints p₀ x).toMul.left
      (⊥ : PrimeSpectrum L) ∈ e₀ ⁻¹ᵁ Q484.Projection.ProjectiveChart.U K 2)
    (ψ₀ : Point ((datum.curve.baseChange L).baseChange ℂ) ≃+ A₀.pointsOver ℂ)
    (compat : ∀ x, ψ₀ (complexPointEmbedding datum.curve L (φ x)) =
      restrictPoints A₀.variety (changeArrow (IsScalarTower.toAlgHom K L ℂ)) (mapFieldPoints p₀ x))
    (hv : ∀ r z Y, Good (datum.base z) datum.marks → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts V₀ f₀ p₀ e₀ s₀ N z Y i
        ∃ hy : (V₀.project _ x).toMul.left (⊥ : PrimeSpectrum L) ∈ e₀ ⁻¹ᵁ Q484.Projection.ProjectiveChart.U K 2,
          vec r z Y i = vectorAt V₀ x (sectionValueAt V₀ e₀ s₀ 2 (V₀.project _ x) hy) k /
            algebraMap K L (c k))
    (expV : (ℂ × ℂ) →+ V₀.ambientPoints ℂ),
    let ρ := restrictPoints V₀.total (changeArrow (IsScalarTower.toAlgHom K L ℂ))
    let sectionV := vectorLocalAtZero V₀ e₀ s₀ ∘ ψ₀
    let inc := vectorPairMap V₀ (algebraMap K ℂ) c
    let lift := gridVectorHom V₀ f₀ ρ
    ∀
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (period : ∀ v, expV (Λ v,quasi v) = 0)
    (chart : ∀ a b, u a ≠ 0 → expV (a,b + E.ζ a) = sectionV (u a) + inc b)
    (p : U) (div : N • q = p) (nz : ∀ i, basePt p i ≠ 0)

    (expP : ∀ i, lift i p = expV (z i,t i)),
    ∃ basis : killedBy N U ≃+ TorsionCoords I N,
    (∀ x i, basePt (basis.symm x).val i = (β.symm (x.1 i)).val) ∧
    (∀ v : killedBy N U, (basis v).1 = 0 → ∀ (i : I) (j : upperMarks i),
      mapFieldPoints (lT i j) v.val = ((κ i j).symm (root ((basis v).2 ⟨(i,j.val),j.property⟩)).val).val) ∧
    let rows := hpOrbitInput q basis β f.symm
    let pts := fun y => combined (basePt (rows y).2.1) (rows y).2.2
    let ok := fun y => Good (pts y) (MarkedProjection.marks mark)
    let Q := fun y i => φ (pts y i)
    let B := fun y => vec (rows y).1 (rows y).2.1 (rows y).2.2
    let A := periodForms ((modeColumns I).trans f)
      (fullPeriods f (twistPeriods Λ quasi) (twistLiftColumns z t) central) (columnFlip ∘ f.symm)
    datum.ScaledVectorData vec ∧ datum.TorusData tor ∧ ∃ emb : H →+ C,
    (∀ i j, uniformMap (E.q i j) = emb (MarkedProjection.marks mark i j)) ∧
    (∀ y i, uniformMap (A.z i (hpComplexCenter y)) = emb (pts y i)) ∧
    ∀ y, ok y → GridValues σ.toRingHom
      (gridPhysicalFamily W basePt mark datum.affine ZMod.val N vec tor (rows y).1 (rows y).2.1 (rows y).2.2) A E
      (fun j => (gridPoint (residuePoint y.toAdd) j : ℂ)) := by
  intro u aff zeroes h₁ h₂ h₃ Λ quasi h exactness inj q β φ hφ outside openChart C _ uniformMap per vec
    T₀ _ _ πT κ incT hi lT _ proj S hsT Op incl _ s chartT hp hq hβ marks hs surj D log law realize
  letI : Algebra L ℂ := σ.toRingHom.toAlgebra
  intro hμ ψ tor liftT w hw hb tin tsur root hroot q₀ hwq _ _ A₀ V₀ deg e₀ _ s₀ hs₀ c hc k f₀ _ p₀ _ hf hp₀ chart₀ ψ₀
    compat hv expV ρ sectionV inc lift vertical period chart p div nz expP
  obtain ⟨b,base,sectionP⟩ := vectorOrbitBase V₀ deg e₀ s₀ hs₀ c hc k f₀ p₀ datum hf chart₀ φ hφ ψ₀
    compat u z t E.ζ expV div nz hq vertical chart expP
  have hproj (i : I) (j : upperMarks i) (v : U) :
      D.model.π (φ (mark i j)) (liftT (.inl i) j v) = φ (basePt v i) := by
    exact (D.sectionLift_base (φ (mark i j)) (πT i j) (κ i j) (S i j) (hsT i j) φ
      (hμ i j) (mapFieldPoints (lT i j) v)).trans (congrArg φ (proj i j v))
  obtain ⟨basis,row,ktor,center⟩ := hpRootDatumKer datum E φ D u
    (D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness)
    liftT hproj tin tsur β root hβ hroot q₀ w hp hwq hw
  refine ⟨basis,row,?_,?_⟩
  · intro v hv i j
    have hz : πT i j (mapFieldPoints (lT i j) v.val) = 0 := by
      rw [proj]
      have hb' := row (basis v) i
      rw [basis.symm_apply_apply,hv] at hb'
      refine hb'.trans ?_
      change (β.symm 0).val = 0
      rw [map_zero]
      rfl
    let x : (πT i j).ker := ⟨mapFieldPoints (lT i j) v.val,hz⟩
    have he := D.sectionLift_kernel (φ (mark i j)) (πT i j) (κ i j) (S i j) (hsT i j) φ (hμ i j) x
    have eq := he.symm.trans (ktor v hv i j)
    have heq : κ i j x = (root ((basis v).2 ⟨(i,j.val),j.property⟩)).val :=
      congrArg SigmaExtension.Point.value eq
    exact congrArg Subtype.val ((κ i j).eq_symm_apply.mpr heq)
  exact gridJointFixed datum E f z t central d σ u aff zeroes h₁ h₂ h₃ h exactness inj b q β φ hφ
    outside openChart uniformMap per vec T₀ πT κ incT hi lT proj S hsT Op incl s chartT base hp
    hq hβ marks hs surj D log law realize hμ w hw hb basis row center V₀ deg e₀ s₀ hs₀ c hc k f₀
    p₀ hf hp₀ chart₀ ψ₀ compat hv expV vertical period chart p div nz sectionP
#print axioms gridSplitKer
end
end Q484.Height.MarkedProjection

