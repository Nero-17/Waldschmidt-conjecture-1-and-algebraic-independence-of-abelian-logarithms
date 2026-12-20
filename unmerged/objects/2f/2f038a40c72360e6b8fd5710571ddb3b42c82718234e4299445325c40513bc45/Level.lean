import Q484.QuantFull.MixedGoodGridAll
import Q484.ReceivingFull.MixedPlaces
import Q484.Mixed.ReceivingLevel
import Q484.MixedFull.MixedGoodGrid
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

theorem mixed_level_closeAll {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    [IsAlgClosed Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (R₀ : E.points) (hR₀ : DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) R₀).toMul)) :
    ∃ Cbad : ℕ, ∀ {n N : ℕ} [NeZero N] (_ : n = 2*g) (_ : ¬ p ∣ N)
    {T : Type} [Fintype T]
    (R : E.points × Additive (T → Kˣ)) (F : IntermediateField K Ω)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (w : T → L)
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = ep (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * w i))
    {ρ : Type} [Fintype ρ] {dim l : ℕ}
    {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ)
    (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))

    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖Sum.elim v w u‖ ≤ δ/2)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord H (Y + ep (t • v))),
    ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = ep (((j : L) / (N : L)) • v) ∧
        ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i)) ∧
    ∀ σ : F →ₐ[K] L, ∃ b : Fin n ⊕ T → ZMod N,
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x,
        receivingVector E T σ (j • Q + label x) =
          j • z + receivingVector E T σ (label (x + j • b)) ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N) (S : (Fin n ⊕ T) → (Fin n ⊕ T) → ZMod N),
          residueRow hd j (x + j • b) S =
            coordinateShear (fun i => ZMod.castHom hd (ZMod ℓ) (b i))
              (residueRow hd j x S)) ∧
      ∃ bad : Finset (FullGrid (Fin n ⊕ T) N),
        bad.card * N^2 ≤ (Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad) *
          Nat.card (FullGrid (Fin n ⊕ T) N) ∧
    ∀ {Kv : Type} [NormedField Kv] (embed : F →+* Kv) (φ : Kv →+* L)
    (iso : Isometry φ) (compat : ∀ a, φ (embed a) = σ a)
    (point : Fin n ⊕ T → Kv) (hpoint : φ ∘ point = Sum.elim v w)
    {U : Type} (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (bits d A J : ℕ)
    (hq : ∀ u m, ‖σ ((q u).coeff m)‖ ≤ (2:ℝ)^bits)
    (hdeg : ∀ u, (q u).totalDegree ≤ d),
    let P := fun u y j => mixedGridPolynomial e h C D label y A J (q u) j
    let a := fun u (x : FullGrid (Fin n ⊕ T) N) => letterCoeff (q u)
      (mixedCoordinates e h C D ((x.1.val:F)/N) (fun i => (gridBlock Q label x (i.map e)).1))
    let B := (2:ℝ)^bits * (max 1 H) ^ d / δ ^ J
    let ev := (MvPolynomial.eval point).comp (MvPolynomial.map embed)
    ∀ u x, x ∉ bad → ∀ j, (∑ i, j i) ≤ J →
      ‖embed (a u x j) - ev (P u (markAddEquiv b x) j)‖ ≤ B * (1/2 : ℝ) ^ (A+1) ∧
      ‖ev (P u (markAddEquiv b x) j)‖ ≤ B := by
  obtain ⟨Cbad,grid⟩ := mixed_good_grid_all (Ω:=Ω) (p:=p) E f fw i hn g hdim R₀ hR₀
  refine ⟨Cbad,?_⟩
  intro n N inst hdg hp T ft R F expE onto ker Q hQ label hl hi ho ep v w hs
  intro ρ fr dim l base params good C H δ D ctrl hD τ e h zero add hd hd1 hv bound
  obtain ⟨z,hz,hexp,shifts⟩ :=
    receiving_level E hM R F expE onto ker Q hQ label hl hi ho ep v w hp hs
  refine ⟨z,hz,hexp,?_⟩
  intro σ
  obtain ⟨b,hbij,hshift,_⟩ := shifts σ
  have shift := fun j u => (hshift j u).1
  obtain ⟨bad,hbad,rows⟩ := grid hdg hp F σ label expE onto ker hl Q z v ep C.U C.coord H
    zero bound b (fun j => (hexp j).1) shift
  refine ⟨b,hbij,hshift,bad,hbad,?_⟩
  intro Kv normKv embed φ iso compat point hpoint U q bits d cut J hq hdeg
  have ht (j : Fin N) : ‖(j.val : L)/N‖ ≤ 1 := by
    have hN : ‖(N : L)‖ = ‖(N : ℚ_[p])‖ := by
      simpa only [map_natCast] using norm_algebraMap' L (N : ℚ_[p])
    have hu : ‖(N : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
    rw [norm_div,hN,hu,div_one]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  exact mixed_places ctrl hD τ σ e h label Q z b (Sum.elim v w) zero
    (fun j => (hexp j).1) shift add hd hd1 hv embed φ iso compat point hpoint ht
    bad rows q bits d cut J hq hdeg

#print axioms mixed_level_closeAll
end Q484.ReceivingFull

