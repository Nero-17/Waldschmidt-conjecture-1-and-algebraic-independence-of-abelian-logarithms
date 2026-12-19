import Q484.HeightFull.MarkedOrbitScale
import Q484.HeightFull.MarkedUnitLiftOrbit
import Q484.HeightFull.MarkedHeightField
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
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
variable {K : I → Type} [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Scales Filter
open Q484.Height.MarkedUnit Q484.HeightGrid
variable [Algebra L ℂ] {C : Type} [AddCommGroup C] [∀ i, Finite (K i)]
include he hs in
theorem markedOrbitSigmaScale (c : L) (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
    (g₂ g₃ : L) (u t : ∀ i, Labels K i → L)
    {Ω : Type} [Field Ω] (W : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (r : I → W.Point) (D₀ : ∀ i, Labels K i → W.Point) (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀)
    (l : L →+* Ω) (ml : ((markedShort g₂ g₃).map l).toAffine = W)
    (extn : SigmaExtension (markedShort g₂ g₃).Point L)
    (q : ∀ i, K i → (markedShort g₂ g₃).Point) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (hq : ∀ i k, q i k ≠ 0) (hr : ∀ i k, markedY (q i k) ≠ 0) (H₀ : Type) [AddCommGroup H₀] (φ₀ : H₀ →+ (markedShort g₂ g₃).Point)
    (T₀ : ∀ i, K i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Lˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    {S aux X Y ζ : ℂ → ℂ} (disc : SlopeDisc S aux X Y ζ ⊤)
    (emb : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = emb a)
    (realize : ∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2) :
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ a : ℕ,
    ∀ᶠ n in atTop, ∀ w : ℕ, 2 ≤ w →
    let N := m n ^ a
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ],
      let σ := algebraMap L F
      let j := markedMapPoint σ g₂ g₃
      let B := (markedShort (σ g₂) (σ g₃)).Point
      ∀ (D : SigmaExtension B F) (emb' : B →+ C) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap L ℂ z) →
      (∀ a, emb' (j a) = emb a) → (∀ a, proj (log' a) = emb' a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) →
      (∀ a z, proj z = emb' a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
    ∀ (f : F →+* Ω) (model : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (Z : Type) [AddCommGroup Z] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (p : Z →+ (I → E.ambientPoints F))
    (hR : ∀ i, p (N • Q) i = restrictPoints E.total (fieldPointArrow L F) (R i))
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff) (mark : ∀ i, K i → A.pointsOver F)
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F)
    (hn : ∀ i j, (2:ℕ) • mark i j ≠ 0)
    (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
    (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
    (base : ∀ i, abscissaLift f model (aff (E.project _
      (restrictPoints E.total (fieldPointArrow L F) (R i)))) = r i)
    (hP : ∀ i j, abscissaLift f model (aff (marks mark i j)) = D₀ i j)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hvec : ∀ x : Multiplicative (Fin d → ZMod N),
      let input := hpOrbitInput Q basis β idx x
      let Y := combined (p input.2.1) (orbitPurePoint (markedVectorBasis E e F β) (x.toAdd ∘ idx.symm))
      let b := fun z i => E.project _ (p z i)
      Good (combined (b input.2.1) input.2.2) (marks mark) →
      ∀ i, ∀ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec input.1 input.2.1 input.2.2 i = vectorAt E (Y i) (sectionValueAt E e s 2 (E.project _ (Y i)) hy) k / algebraMap L F c),
    let b := fun z i => E.project _ (p z i)
    ∀ (φ : A.pointsOver F →+ B), Function.Injective φ →
    ∀ (T : ∀ i, K i → Type) [∀ i k, AddCommGroup (T i k)]
        (pr : ∀ i k, T i k →+ (A.pointsOver F)) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
        (sec : ∀ i k, A.pointsOver F → T i k) (hsec : ∀ i k a, pr i k (sec i k a) = a)
        (lift : ∀ i k, Z →+ T i k),
      (∀ i k z, pr i k (lift i k z) = b z i) →
      (∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
      (∀ i k, φ (mark i k) = j (q i k)) →
      ∀ (incl : H₀ →+ (A.pointsOver F)) (inclT : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ (incl a) = j (φ₀ a)) →
      (∀ i k, inclT i k (x₀ i k) = lift i k (N • Q)) →
      (∀ i k a, incl (pr₀ i k a) = pr i k (inclT i k a)) →
      (∀ i k u, inclT i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map σ.toMonoidHom u))).val) →
      (∀ i k, inclT i k (s₀ i k (pr₀ i k (x₀ i k))) = sec i k (incl (pr₀ i k (x₀ i k)))) →
    let tor := hpMarkedTor pr κ sec hsec (fun i k => lift i k)
    let coords := gridPhysicalFamily (markedShort g₂ g₃) b mark aff ZMod.val N vec tor
    let pts := orbitProjectiveGrid Q basis β idx 1 (Q484.Height.MarkedProjection.projection b mark coords)
    ∃ baseH : ℝ, 0 ≤ baseH ∧ baseH ≤ smoothR (m n)^w ∧
      ∀ y : Fin d → ZMod N, jointEnvelope (fun z => ∃ l, ratio (pts (Multiplicative.ofAdd y)) l = z) baseH := by
  intro m deg hscale a
  obtain ⟨bound,nn,units⟩ := markedLiftOrbit (fun P => H (abscissaLift l ml P)) h₀
    extn q originPt hA hq hr H₀ φ₀ T₀ pr₀ κ₀ s₀ hs₀ x₀ disc emb proj periods exactness log law realize simple ode
  filter_upwards [markedOrbitScale E e he s hs k R c A₀ hmodel g₂ g₃ u t W h hh norm H
    parallelogram r D₀ h₀ diff bound nn hscale a] with n row
  intro w hw N F _ _ _ _ σ j B D emb' log' comp comm law' realize' nz hp hy f model d _ idx
    Z _ Q basis β p hR aff inj mark vec hn hu ht base hP compat hvec b φ hinj T instT
    pr κ sec hsec lift hl hμ heq incl inclT ec tx tp tk ts tor
  letI := instT
  refine row w hw F f model d idx Z Q basis β p hR aff inj mark vec tor hn hu ht base hP compat hvec ?_
  have mf : ((markedShort (σ g₂) (σ g₃)).map f).toAffine = W := by
    unfold σ
    rw [← vectorGridShort (L:=F) g₂ g₃]
    exact model
  obtain ⟨pos,scale,para,_,comparison⟩ := markedHeightField W h hh norm H h₀ parallelogram diff f mf
  exact units F D emb' log' comp comm law' realize' nz hp hy (fun P => H (abscissaLift f mf P))
    (markedHeightField_change W h hh norm H h₀ parallelogram diff σ g₂ g₃ l ml f mf)
    pos scale para comparison Z (A.pointsOver F) φ hinj mark T pr κ sec hsec lift b hl hμ heq
    (N • Q) Q N d basis β idx.symm rfl incl inclT ec tx tp tk ts

#print axioms markedOrbitSigmaScale
end Q484.HeightFull
