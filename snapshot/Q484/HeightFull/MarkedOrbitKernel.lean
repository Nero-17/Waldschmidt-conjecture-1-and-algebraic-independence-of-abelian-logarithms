import Q484.HeightFull.MarkedOrbitSelected
import Q484.HeightFull.MarkedOrbitVectorLink
import Q484.HeightFull.GoodFixedKer
import Q484.HeightComplex.SchemeAffineProjection
import Q484.HeightComplex.MarkedFixedKerJoint
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance orbitKernelLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
local notation "Ku" => (upperMarks (I:=I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
open Q484.CompareFull Q484.MovingCompare Q484.Readout Q484.Upper
open Q484.Main Q484.Curve
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local instance orbitKernelProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
include he hs in
theorem markedOrbitKernel (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (W : WeierstrassCurve.Affine Ω)
    (M : WeierstrassCurve L) [M.IsElliptic] [(markedShort g₂ g₃).IsElliptic]
    (int₁ : IsIntegral ℤ M.a₁) (int₂ : IsIntegral ℤ M.a₂) (int₃ : IsIntegral ℤ M.a₃)
    (int₄ : IsIntegral ℤ M.a₄) (int₆ : IsIntegral ℤ M.a₆)
    (eq₂ : g₂ = M.c₄ / 12) (eq₃ : g₃ = M.c₆ / 216)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (heightNorm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀)
    (l : L →+* Ω) (ml : ((markedShort g₂ g₃).map l).toAffine = W)
    (extn : SigmaExtension (markedShort g₂ g₃).Point L)
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀) (sur : Function.Surjective φ₀)
    (points : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ points)
    (P : ∀ i, Ku i → A.points) (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (G : Over (Spec (.of L))) [GrpObj G] [IsCommMonObj G]
    (T : ∀ i, Ku i → Over (Spec (.of L))) [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (toBase : ∀ i j, T i j ⟶ A.variety) [∀ i j, IsMonHom (toBase i j)]
    (liftT : ∀ i j, G ⟶ T i j) [∀ i j, IsMonHom (liftT i j)]
    (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    (Rstar : schemePoints G (fieldSource L)) (hR : ∀ i, markedGroundMap (liftV i) Rstar = R i)
    (inc : ∀ i j, IntegralTorus.schemeTorus L Unit ⟶ T i j)
    (κ₀ : ∀ i j, (markedGroundMap (toBase i j)).ker ≃+ Additive Lˣ)
    (hi₀ : ∀ i j a, ((κ₀ i j).symm a).val.toMul = IntegralTorus.unitSections L Unit (fun _ => a) ≫ inc i j)
    (s₀ : ∀ i j, A.points → schemePoints (T i j) (fieldSource L))
    (hs₀ : ∀ i j a, markedGroundMap (toBase i j) (s₀ i j a) = a)
    (data : MarkedArchClassical E e s c g₂)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (period : PeriodPair) (lat : ∀ z, data.S z = 0 ↔ z ∈ period.lattice)
    (degE : E.degree = 1)
    (family : ∀ σ : L →+* ℂ, letI : Algebra L ℂ := σ.toAlgebra
                             MarkedArchClassical E e s c g₂) :
    ∀ (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (hproj : proj = (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC))
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = Point.some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ proj z = 0)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (realize : ∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
      sigmaMultiply data.S (log a) (log b) (log c)),
    ∀ (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
      (d a : ℕ) (ha : 2 ≤ a) (δ : ℝ) (hδ : 0 < δ) (hle : δ ≤ 1)
      (timeA : ℝ) (idx : Fin d ≃ Col I (PairIndex I))
      (E₀ : EllipticChart (Labels (upperMarks (I:=I))))
      (hS : E₀.S = data.S) (hX : E₀.X = data.X) (hY₀ : E₀.Y = data.Y) (hζ₀ : E₀.ζ = data.ζ)
      (logZ logT : I → ℂ) (units : ∀ i, Ku i → Lˣ) (central : PairIndex I → ℂ)
      (hΩ : (twistPeriods data.Λ data.quasi).det = twistTau)
      (oneVar : ∀ i, FW.OneVariable data.periods (hpPoleMarks E₀ i))
      (hadd : ∀ i, FW.Addition data.periods E₀ i (hpPoleMarks E₀ i))
      (sigma : SigmaPeriods E₀.S data.Λ data.quasi)
      (zeroS : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period data.periods k)
      (per : ∀ k, proj (FW.period data.periods k) = 0)
      (ker : ∀ z, proj z = 0 → ∃ k, z = FW.period data.periods k)
      (indep : ∀ i, LinearIndependent ℤ (fun j => proj (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
      (Y : ∀ i, Labels (upperMarks (I:=I)) i → L) (imag : L)
      (fixed : fixedKerSignature prime place d ha hδ hle timeA idx E₀ data.Λ data.quasi logZ logT
        (algebraMap L ℂ) units central hΩ data.periods oneVar hadd sigma data.eq zeroS proj per ker indep add
        g₂ Y imag (15 * ∑ i, Fintype.card (Ku i)))
      (injΛ : Function.Injective data.Λ)
      (projV : ∀ z t, E.project _ (data.expV (z,t)) = data.projC z)
      (originPt : (markedShort g₂ g₃).Point) (horigin : addOrderOf originPt = 0)
      (Op : ∀ i, Ku i → Over (Spec (.of L))) (inclT : ∀ i j, Op i j ⟶ A.variety) [∀ i j, Mono (inclT i j)]
      (secT : ∀ i j, Op i j ⟶ T i j)
      (chartK : ∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j →
        ∃ v : fieldSource L ⟶ Op i j, v ≫ inclT i j = b.toMul ∧ v ≫ secT i j = (s₀ i j b).toMul)
      (hμK : ∀ i j a b, κ₀ i j ⟨s₀ i j a + s₀ i j b - s₀ i j (a+b), by
        change markedGroundMap (toBase i j) _ = 0
        rw [map_sub,map_add,hs₀,hs₀,hs₀,sub_self]⟩ = extn.μ (φ₀ a) (φ₀ b) (φ₀ (P i j)))
      (hunit : ∀ i j, ∃ v : fieldSource L ⟶ Op i j,
        v ≫ inclT i j = Rstar.toMul ≫ (liftV i ≫ E.projection) ∧
        ((Additive.ofMul (Rstar.toMul ≫ liftT i j) : schemePoints (T i j) (fieldSource L)) -
          Additive.ofMul (v ≫ secT i j)).toMul =
          IntegralTorus.unitSections L Unit (fun _ => Additive.ofMul (units i j)) ≫ inc i j),
    let e₀ := (modeColumns I).trans idx.symm
    let flip := columnFlip ∘ idx
    let w := max 157 (⌈timeA⌉₊+1) + 7
    let matrix := fullPeriods idx.symm (twistPeriods data.Λ data.quasi) (twistLiftColumns logZ logT) central
    let mats : Fin a → Matrix (Fin d) (Fin d) ℂ := fun _ => jetSymbol
      (algebraicMatrix e₀ (fun i j => E₀.ζ (E₀.q i j)) E₀.q matrix flip)
    ∃ limit : ℕ, Fintype.card Idx + 15 * ∑ i, Fintype.card (Ku i) ≤ limit ∧
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ {θ : ℝ}, 0 ≤ θ → ∀ᶠ n in atTop,
    let N := m n ^ a
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F] (σF : F →ₐ[ℚ] ℂ),
    letI : Algebra F ℂ := σF.toRingHom.toAlgebra
    ∀ [IsScalarTower L F ℂ],
    let σ := algebraMap L F
    let B := ((markedShort g₂ g₃).baseChange F).Point
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    ∃ (log' : B → ℂ) (D : SigmaExtension B F),
      (∀ a, uni (log' a) = complexPointEmbedding (markedShort g₂ g₃) F a) ∧
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply data.S (log' a) (log' b) (log' c)) ∧
    let Z := schemePoints G (Over.mk (fieldSpecMap L F))
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) (liftV i))
    let pr := fun i j => mapFieldPoints (L:=F) (toBase i j)
    let lift := fun i j => mapFieldPoints (L:=F) (liftT i j)
    ∀ [NeZero N] [Nonempty (Fin ⌈(X (m n))^3⌉₊)]
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedY (φ₀ a)))
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F),
    let incl := restrictPoints A.variety (fieldPointArrow L F)
    let mark := fun i j => incl (P i j)
    let φ := aff
    ∀ (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hvec : ∀ r z Y, Good (fun i => E.project _ (p z i)) mark → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E liftV (𝟙 A.variety) e s N z Y i
      ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        vec r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k / algebraMap L F c),
    ∀ (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (norm : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    (cop : ¬ prime ∣ N),
    let b := fun z i => E.project _ (p z i)
    ∀ (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
      (sec : ∀ i j, A.pointsOver F → schemePoints (T i j) (Over.mk (fieldSpecMap L F)))
      (hsec : ∀ i j a, pr i j (sec i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint L F Unit (fun _ => a) ≫ inc i j) →
      (∀ i k z, pr i k (lift i k z) = b z i) →
      (∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
    let base : Z →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    ∃ (hz : (data.projC 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U L 2)
    (mem : ∀ z ∉ period.lattice, (data.projC z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2)
    (hcoords : ∀ z (hn : z ∉ period.lattice), pivotRatios e 2 (data.projC z) (mem z hn) = ![data.X z,data.Y z / 2,1])
    (haff : ∀ z ∉ period.lattice, ∃ h, uni z = Point.some (data.X z) (data.Y z/2) h)
    (hzero : ∀ z ∈ period.lattice, uni z = 0)
    (hcompat : ∀ (v : A.pointsOver F) z,
      data.projC z = restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) v →
      complexPointEmbedding (markedShort g₂ g₃) F (aff v) = uni z),
    let datum := schemeAffineDatum e (markedShort g₂ g₃) aff period data.projC data.onto hz mem data.X data.Y hcoords uni haff hzero hcompat inj
      (fun i => liftV i ≫ E.projection) (fun _ => inferInstance) P
    ∀ (power c₀ : ℕ) (heightE C₀ uCost boundA C : ℝ) (w₀ : Col I (PairIndex I) → ℂ)
    (fw : complexBallApproximation F)
    (hu : ((w+w+50+130:ℕ):ℝ) ≤ uCost)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m n:ℝ)^(a * (labelExponent I + 2) + 1))
    (hC₀ : ((w+154+50:ℕ):ℝ) ≤ C₀) (hC : 1 ≤ C)

    (Q : Z) (hQ : N • Q = restrictPoints G (fieldPointArrow L F) Rstar)
    (β₀ : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (hiσ : σF (algebraMap L F imag) = Complex.I)
    (h₂ : σF (algebraMap L F g₂) = E₀.g₂)
    (hY : ∀ i j, σF (algebraMap L F (Y i j)) = E₀.Y (E₀.q i j))
    (grididx : Fin (a*(⌈X (m n)^3⌉₊*d)) ≃ Fin a × (Fin ⌈(X (m n))^3⌉₊) × Fin d)
    (V : Fin a → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * mats t = 1)
    (hbase : (Fin a → Fin d) → L)
    (vals : (Fin a → Fin d) → F) (hbase₀ : ∀ i, vals i = algebraMap L F (hbase i))
    (hdir : globalFullTransform mats (fun i => σF (vals i)) = fun x => ∏ t, (w₀ ∘ idx) (x t))
    (ζ : F) (hrootval : σF ζ = ZMod.stdAddChar (1 : ZMod (N))) (hroot : ζ ^ (N) = 1)
    (big small : ℝ) (hB : 1 ≤ big) (hB' : big ≤ ((m n):ℝ)^boundA) (hb : 1 ≤ small) (hb' : small ≤ ((m n):ℝ)^boundA)
    (hM : ∀ t i j, ‖mats t i j‖ ≤ big) (hV : ∀ t i j, ‖V t i j‖ ≤ big)
    (hdv : ∀ i, (c₀:F)*vals i ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (vals i)‖ ≤ small) (hb₁ : small ≤ ((m n):ℝ)^power) (hB₁ : big ≤ ((m n):ℝ)^power)
    (hp : ∀ i j, uni (E₀.q (.inl i) j) = complexPointEmbedding datum.curve F (φ (datum.marks i j)))
    (hnmarks : ∀ i j, φ (MarkedProjection.marks datum.marks i j) ≠ 0)
    (hsE : ∀ i j, E₀.s i j = -2 * E₀.X (E₀.q i j) / E₀.Y (E₀.q i j))
    (chartT : ∀ i j b, b ≠ 0 → b ≠ datum.marks i j → b ≠ -datum.marks i j →
       ∃ uni : (Over.mk (fieldSpecMap L F)) ⟶ Op i j, uni ≫ inclT i j = b.toMul ∧ uni ≫ secT i j = (sec i j b).toMul)
    (good : Good (datum.base (restrictPoints G (fieldPointArrow L F) Rstar)) datum.marks)
    (vker : datum.rawVectorKernel liftT ≃+ (I → F))
    (vsur : ∀ (a : I → schemePoints A.variety (Over.mk (fieldSpecMap L F)))
        (b : ∀ i j, schemePoints (T i j) (Over.mk (fieldSpecMap L F))),
      (∀ i j, pr i j (b i j) = a i) →
      ∃ x, (∀ i, datum.base x i = a i) ∧ ∀ i j, mapFieldPoints (liftT i j) x = b i j)
    (divMark : ∀ i j, ∃ y, (N : ℕ) • y = datum.marks i j)
    (expP : ∀ i, gridVectorHom E liftV (restrictPoints E.total (changeArrow (IsScalarTower.toAlgHom L F ℂ))) i
      (restrictPoints G (fieldPointArrow L F) Rstar) = data.expV (logZ i,logT i)),
    ∃ β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N,
    ∃ (Q : Z) (div : N • Q = restrictPoints G (fieldPointArrow L F) Rstar),
    ∃ basis : killedBy N Z ≃+ TorsionCoords I N,
    (∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val) ∧
    (∀ v : ℤ × ℤ, complexPointEmbedding (markedShort g₂ g₃) F (aff (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = uni (data.Λ v / (N:ℂ))) ∧
    (∃ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) ∧
      ∀ v, (basis v).1 = 0 → ∀ (i : I) (j : upperMarks i), lift i j v.val = ((κ i j).symm (root ((basis v).2 ⟨(i,j.val),j.property⟩)).val).val) ∧
    let act := columnProduct (columnLinear N (restrictPoints G (fieldPointArrow L F) Rstar) Q div
      (fun g : F ≃ₐ[L] F => smul_extendPoints g Rstar) basis) (pureRepresentation N β)
    ModelAt L F a d (m n) ((deg n:ℝ)^((1+θ)/2)) (a * (labelExponent I + 2) + 1) power c₀ heightE ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(limit+2):ℕ):ℝ)))
      C₀ uCost timeA boundA C ⊥ (fun g₁ => orbitGridUnit (N := N) idx (act g₁)) (w₀ ∘ idx) := by
  intro proj hproj affine zeros lg law realize place _ _ d a ha δ hδ hle timeA idx E₀ hS hX hY₀ hζ₀
    logZ logT units central hΩ oneVar hadd sigma zeroS per ker indep add Y imag fixed injΛ projV
    originPt horigin Op inclT _ secT chartK hμK hunit
  subst proj
  let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
  let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
  have exactness : ∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z := fun z => (zeros z).symm.trans ((data.hz z).trans (data.exactness z))
  have surj : Function.Surjective proj := moveL.surjective.comp (u.surjective.comp data.onto)
  intro e₀ flip w matrix mats
  unfold fixedKerSignature at fixed
  obtain ⟨limit,hlimit,maker⟩ := fixed
  refine ⟨limit,hlimit,?_⟩
  intro m deg scale θ hθ
  filter_upwards [maker scale hθ,markedOrbitSelected E e he s hs k R c hc A₀ hmodel g₂ g₃ prime Cp
    W M int₁ int₂ int₃ int₄ int₆ eq₂ eq₃ h hh heightNorm H parallelogram h₀ diff l ml extn φ₀ inj₀ sur points ind P labels
    G T toBase liftT liftV Rstar hR inc κ₀ hi₀ s₀ hs₀ data u rep period lat degE family proj rfl
    affine zeros lg law realize scale a (by omega)] with n chooseAt rate
  intro N F _ _ _ _ σF
  letI : Algebra F ℂ := σF.toRingHom.toAlgebra
  intro _ σ B move uni
  obtain ⟨lgF,D,lawF,realizeF,row⟩ := rate w (by unfold w; omega) F
  refine ⟨lgF,D,lawF,realizeF,?_⟩
  intro Z p pr lift _ _ aff inj hx hy vec incl mark φ compat hvec embedP norm cop b κ sec hsec hi hp hμ base
  obtain ⟨hz,mem,hcoords,haff,hzero,hcompat,applyModel⟩ :=
    row d idx aff inj hx hy vec compat hvec place embedP norm cop κ sec hsec hi hp hμ δ hle limit hlimit
  refine ⟨hz,mem,hcoords,haff,hzero,hcompat,?_⟩
  intro datum power c₀ heightE C₀ uCost boundA C w₀ fw hu hfield hC₀ hC Q hQ β₀ hiσ h₂ hY grididx V
    hVM hbase vals hbase₀ hdir ζ hrootval hroot big small hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    hpMark hnmarks hsE chartT good vker vsur divMark expP
  apply applyModel power c₀ heightE C₀ uCost boundA C timeA θ w₀ fw hu hfield hC₀ hC data.Λ
  obtain ⟨mapK,mapφ,embK,embF,comm,lawK,lawF'⟩ := markedFixedKerJoint g₂ g₃ proj lg law φ₀ inj₀ aff inj hx hy lgF lawF
  obtain ⟨hiF,chartF,compatF,chF,hprojF⟩ := markedOrbitVectorLink (F:=F) E e s c g₂ g₃ data u rep degE k projV aff inj compat
  obtain ⟨outside,openChart⟩ := schemeAffinePlane e (markedShort g₂ g₃) aff period data.projC data.onto hz mem data.X data.Y hcoords uni haff hzero hcompat
  obtain ⟨hbase',hφ,hm⟩ := schemeAffineProjection e (markedShort g₂ g₃) aff period data.projC data.onto hz mem data.X data.Y hcoords uni haff hzero hcompat inj E liftV P
  obtain ⟨affF,zeroF,exactF,surjF,_⟩ := markedArchUni g₂ g₃ proj affine zeros exactness surj F
  have part := chooseAt (F:=F) G A.variety Rstar power c₀ heightE C₀ uCost boundA C Q hQ β₀ w₀
    σF hiσ h₂ hY grididx V hVM hbase vals hbase₀ hdir ζ hrootval hroot big small hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    datum vec (gg:=data.U₀) (by rw [hS,hX,hY₀,hζ₀]; exact data.disc)
  have step := part uni (by rw [hS,hX,hY₀]; exact affF) (by rw [hS]; exact zeroF)
    rfl rfl rfl exactF injΛ aff inj outside openChart T pr κ inc hi liftT
    (by rw [hbase']; exact hp) Op inclT secT hpMark hnmarks hsE surjF D lgF lawF
    (by rw [hS]; exact realizeF) toBase sec hsec hμ chartT
  have joint := step (AV:=A) (fun x => (IsScalarTower.algebraMap_apply L F ℂ x).symm) hunit good
    P (fun _ _ => rfl) κ₀ hi₀ s₀ hs₀ chartK extn φ₀ sur originPt horigin mapK mapφ embK embF comm lg lawK lawF'
    (by rw [hS]; exact realize) hμK vker vsur divMark
  have applied := joint E degE e s hs (fun _ => c) (fun heq => hc (congrFun heq k)) k liftV
    (𝟙 A.variety) (fun i => (Category.comp_id _).symm) hiF chartF (move.trans (moveL.symm.trans u.symm))
    compatF (by rw [hbase']; exact hvec) data.expV
  exact applied data.vertical data.periodV (by rw [hζ₀]; exact chF) hprojF (fun i => (good i).1) expP

#print axioms markedOrbitKernel
end Q484.HeightFull
