import Q484.Main.NamedChart
import Q484.Readout.ScaledLetter
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Main Q484.Scales
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
open Topology Q484.Division
theorem namedSampling {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] {p : ℕ}
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {e : (Fin n → L) → E.ambientPoints L} {l : E.points →+ (Fin n → L)}
    (c : E.parameters (Fin n)) (good : chartGood c)
    (h : receivingChart Ω p E e l) (hggk : GGKComparison (K := K) A) :
    ∃ (m₀ : ℕ) (u₀ : A.variety.left ⟶ space (Fin m₀) K) (i : Fin m₀),
      IsClosedImmersion u₀ ∧ u₀ ≫ projection (Fin m₀) K = A.variety.hom ∧
      pointSupport A.variety A.origin ∈ u₀ ⁻¹ᵁ U K i ∧
      ∃ (hV : IsAffineOpen (u₀ ⁻¹ᵁ U K i))
        (s : (u₀ ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
        (hs : s ≫ E.projection.left = (u₀ ⁻¹ᵁ U K i).ι)
        (q : poly K i →ₐ[K] Γ(A.variety.left,u₀ ⁻¹ᵁ U K i)),
        Function.Surjective q ∧ (∀ p, q p = u₀.app (U K i) (chartEquiv K i p)) ∧
        ∃ (a b : ℕ) (t₀ : Fin a → Γ(A.variety.left,u₀ ⁻¹ᵁ U K i))
          (w : Fin b → Γ(A.variety.left,u₀ ⁻¹ᵁ U K i)) (δ : Γ(A.variety.left,u₀ ⁻¹ᵁ U K i)),
          δ ≠ 0 ∧ Dense (A.variety.left.basicOpen δ : Set A.variety.left) ∧
          SectionBounds K (fun j => q (X j)) t₀ w δ ∧
          Function.Surjective (aeval (R := K) (localizedFamily δ t₀ w)) ∧
          IsAffineOpen (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) ∧
          Function.Surjective (aeval (R := K) (totalCoords E hV δ s hs (localizedFamily δ t₀ w))) ∧
          ∃ f : A.variety.left ⟶ space (Veronese.Coord (Fin m₀)) K, IsClosedImmersion f ∧
            f ≫ projection (Veronese.Coord (Fin m₀)) K = A.variety.hom ∧
            f ⁻¹ᵁ U K none = A.variety.left.basicOpen δ ∧ Nonempty (f ⁻¹ᵁ U K none) ∧
      let Z := E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ
      let Y := totalCoords E hV δ s hs (localizedFamily δ t₀ w)
    ∃ B : ℝ, 0 < B ∧ ∀ W ∈ 𝓝 (0 : Fin n → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P)) ∧
        uniformReceiving (Ω := Ω) E e (l P) Z Y B p P ∧
        ∃ (r : ℤ) (hx : pointSupport E.total (r • P).toMul ∈ Z),
          characterControl (receivingRegular E Z Y hx) c good P ∧
    let point₀ := P
    let params₀ := c
    fanWan84 A u₀ i q → ∀ (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ k₀, ∃ a : ℤ, z k₀ = a)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {scale aux : ℕ → ℕ} (hscale : PaperScale scale aux) {k : ℕ} (_ : 0 < k),
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    let t := baseCoordinates ℂ params₀ good
    let U := u₀ ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage u₀
    let coord := fun k => q (X k)
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let ρ := ((Fin a) ⊕ (Fin b) ⊕ Unit) ⊕ Fin E.degree
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ t₀ w)) hx
    ∃ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    0 ≤ P ∧ 1 ≤ Q₀ ∧ (∀ v, exp (period (u v)) = E.ambientKernel ℂ v) ∧
    ∃ H : ℝ, 0 ≤ H ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∃ (B₃ T₃ : ℝ) (r₃ : ℕ), 1 ≤ B₃ ∧ 1 ≤ T₃ ∧
    ∃ (c a₂ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    let R := fun j => smoothR (scale j)
    ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β →
    let M₂ := fun j => ⌈precision α (scale j) (aux j) * R j ^ β⌉₊
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in atTop,
    let N := scale j ^ k
    let eta := (R j ^ b)⁻¹
    let W := R j ^ (b*r₃+1)
    let r := 1 / R j ^ ((b*r₃+1)*m₀+b+2)
    0 < r ∧ r ≤ 1 ∧ 1 ≤ W ∧ 0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R j⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    ∀ {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra K L] [Algebra K Ω]
      [Algebra L Ω] [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] {l : ℕ}
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (_ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • mark))
      (_ : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
        periodValue (exp.comp period.toLinearMap.toAddMonoidHom) N v)
      (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
      (_ : N • Q = restrictPoints E.total (fieldPointArrow K L) point₀),
    ∃ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (weight : FullGrid (Fin n) N → InfinitePlace L → ℝ),
      (∀ x, I x ≠ ⊥) ∧ (∀ x, normalizedLogNorm (I x) ≤ H * (1 + Real.log N) + Real.log N) ∧
      (∀ x, Q484.Local.maximalRow C Q label x (I x)) ∧
      (∀ x w, 0 ≤ weight x w) ∧
      (∀ x, coefficientCost ∅ (fun _ => 0) (weight x) ≤ H * (1 + Real.log N)) ∧
      (∀ x (w : InfinitePlace L), rowHeight C Q label x w.embedding ≤ 2 * Real.exp (weight x w)) ∧
    let rad := fun x ψ => rowGridRadius C Q label x ψ r M₁ m₀
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin l → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C params₀ good Q label e rad z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin l → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C params₀ good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (rad x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      let τ := (conjugateEmbedding K L Ω 1).toRingHom
      ∀ (J : ℕ),
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y]
        (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        (H : Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : Option (Fin n) → Fin n → ℤ) (a₀ : ℤ) (δ : ℂ)
        (_ : ∀ j y, H j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
        (_ : H none (t mark) = 2 * Real.pi * Complex.I * a₀ + δ)
        (L₀ : ℝ) (_ : 1 ≤ L₀) (_ : ∀ a k, ‖(m a k : ℂ)‖ ≤ L₀)
        (bits : ℕ) {err : ℝ}
        (S : Finset (Fin l → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (_ : 0 ≤ err)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S) (p : Equiv.Perm (FullGrid (Fin n) N)),
        let A₀ := Real.exp (2 * ‖δ‖ + ∑ j, ‖characterDirection H δ i (fun j => e j) (Pi.single j 1)‖)
        let M := M₂ j
        let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
        let B₀ := C₂ * (M : ℝ)^g * Real.exp (C₂ * L₀ * (eta ^ c)⁻¹)
        let T := Real.exp (C₀ * L₀ * (eta ^ a₂)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^M
        let mass := ∑ a, ∑ k, ‖(H a).comp ((period.trans t).toLinearMap.comp u) (Pi.single k 1)‖
        let B := (P * (B₀ * (1 + eta⁻¹) * Q₀^M)) ^ (n+1) * Real.exp mass
        let H₀ := ((n+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T ^ (n+1) * Real.exp (mass * W) +
          2 * Real.exp (C₁ * L₀ * (eta ^ a₁)⁻¹) ^ (n+1)
        let b := stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a₀ m x).val / N))
          (fun _ => fun j => characterDirection H δ i (fun j => e j) (Pi.single j 1))
        8 * (mass * W) ≤ (M : ℝ) →
        8 * (‖δ‖ * W) ≤ (M : ℝ) →
        2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) * W ^ D) +
            (H₀ * Real.exp (‖δ‖ * W) + 2 * A₀) * (1 / 2 : ℝ) ^ M ≤ err →
        ∃ U : Matrix Y Y L,
          jetPresentation S idx p (algebraMap K L imagRoot) bits D rad z U ∧
          (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
            ((I (p.symm (idx y).1))^D * ((I (p.symm (idx y).1))^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
          (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits)) * ((rowHeight C Q label (p.symm (idx y).1) ψ * 2 ^ n)^D / rad (p.symm (idx y).1) ψ ^ J)) ∧
          ∀ g : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, U.map (τ.comp g.toRingEquiv.toRingHom) =
            shiftedJet S idx p (fun x => b (fullGridPerm label hi ho Q hf g x)) + M₀ + E₀ ∧
            M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J := by
  obtain ⟨m,u,i,hu,he,hm,hV,s,hs,q,hq,happ,a,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne,B,hB,select⟩ := named_chart c good h hggk
  refine ⟨m,u,i,hu,he,hm,hV,s,hs,q,hq,happ,a,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne,B,hB,?_⟩
  intro W hW
  obtain ⟨P,g,hd,hg,hz,hp,small,div,recv,r,hx,ctrl⟩ := select W hW
  refine ⟨P,g,hd,hg,hz,hp,small,div,recv,r,hx,ctrl,?_⟩
  intro point₀ params₀ fw period exp hexp onto ker mark scale aux hscale k hk
  exact scaledLetter E period exp hexp onto ker u i he hm q happ s hs fw δ t₀ w hbounds
    (x₀ := (r • P).toMul) hx haff hall c good f hf none hopen P
    (silvermanHeight_of_ggk hggk) mark hscale hk

end Q484.Readout

