import Q484.ZeroReceive.Analytic
import Q484.QuantFull.AnalyticPlaces
import Q484.QuantFull.TorusReceive
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

theorem combinedPlacesAll {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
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
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖Sum.elim v w u‖ ≤ δ/2)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord H (Y + ep (t • v))),

    ∀ (hw : ∀ i, ‖w i‖ ≤ (p:ℝ)⁻¹/2) {Place : Type} (places : Finset Place)
      (σ : ∀ _ : ↥places, F →ₐ[K] L)
      (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
      [∀ v, CharZero (Kv v)] [∀ v, CompleteSpace (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
      (embed : ∀ v, F →+* Kv v) (φ : ∀ v, Kv v →+* L)
      (iso : ∀ v, Isometry (φ v)) (compat : ∀ v a, φ v (embed v a) = σ v a)
      (point : ∀ v, Fin n ⊕ T → Kv v) (hpoint : ∀ v₀, φ v₀ ∘ point v₀ = Sum.elim v w)
      {U : Type} (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
      (bits d cut J : ℕ)
      (hq : ∀ v₀ u m, ‖σ v₀ ((q u).coeff m)‖ ≤ (2:ℝ)^bits)
      (hdeg : ∀ u, (q u).totalDegree ≤ d),
    let Y := FullGrid (Fin n ⊕ T) N
    let h := mixedDirectionIndex e ιe
    let P := fun u y (j : Fin l → ℕ) => mixedGridPolynomial e h C D label y cut (max J (∑ i, j i)) (q u) j
    let a := fun u (x : FullGrid (Fin n ⊕ T) N) => letterCoeff (q u)
      (mixedCoordinates e h C D ((x.1.val:F)/N) (fun i => (gridBlock Q label x (i.map e)).1))
    let B := (2:ℝ)^bits * (max 1 H)^d / δ^J
    let ev := fun v₀ => (MvPolynomial.eval (point v₀)).comp (MvPolynomial.map (embed v₀))
    (∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ 2*(cut+J)+cut) ∧
    ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = ep (((j : L)/(N:L)) • v) ∧
       ∀ i, ((j • z).2.toMul i : L) = exp (((j:L)/(N:L))* w i)) ∧
    ∃ (b : Place → Fin n ⊕ T → ZMod N) (except : ↥places → Finset Y),
      (∀ v₀ : ↥places, ∀ (j:ℕ) x, receivingVector E T (σ v₀) (j • Q + label x) =
           j • z + receivingVector E T (σ v₀) (label (x + j • b v₀.val))) ∧
      (∀ v₀, (except v₀).card * N^2 ≤ (Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad) * Nat.card Y) ∧
      (0 < (p:ℝ)⁻¹) ∧ (p:ℝ)⁻¹ ≤ 1 ∧ ((p:ℝ)⁻¹)^(p-1) ≤ (p:ℝ)⁻¹ ∧
      (∀ t : ↥places, ‖(p : Kv t)‖ = (p:ℝ)⁻¹) ∧
      (∀ t : ↥places, ∀ i : T, ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2) ∧
      (∀ x i, (gridRoot label x i : F)^N = 1) ∧
      (∀ (t : ↥places) (x : Y) i, embed t (gridTorus label Q x i : F) =
        exp ((((markAddEquiv (b t.val) x).1.val : Kv t) / N) * point t (.inr i)) *
        embed t (gridRoot label (markAddEquiv (b t.val) x) i : F)) ∧
      ∀ (v₀ : ↥places) u x, x ∉ except v₀ → ∀ j, (∑ i, j i) ≤ J →
       ‖embed v₀ (a u x j) - ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B * (1/2:ℝ)^(cut+1) ∧
       ‖ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B := by
  obtain ⟨Cbad,grid⟩ := analyticPlacesAll (Ω:=Ω) (p:=p) E hM f fw i hn g hdim R₀ hR₀
  refine ⟨Cbad,?_⟩
  intro n N inst hdg hp T ft R F expE onto ker Q hQ label hl hi ho ep v w hs
  intro ρ fr dim l base params good C H δ D ctrl hD τ e ιe zero add hd hd1 hv bound
  intro hw Place places σ Kv normKv charKv compKv ultraKv embed φ iso compat point hpoint
  intro U q bits d cut J hq hdeg Y h P a B ev
  obtain ⟨hdegP,z,hz,hexp,b,bad,hshift,hbad,ha⟩ := grid hdg hp R F expE onto ker Q hQ label hl hi ho ep v w hs
    ctrl hD τ e ιe zero add hd hd1 hv bound places σ Kv embed φ iso compat point hpoint q bits d cut J hq hdeg
  have hiφ (t : ↥places) (x : Kv t) : ‖φ t x‖ = ‖x‖ := by
    simpa [dist_zero_right] using (iso t).dist_eq x 0
  have pn : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpv (t : ↥places) : ‖(p : Kv t)‖ = (p:ℝ)⁻¹ := by
    rw [← hiφ t, map_natCast]
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  have hu (t : ↥places) (i : T) : ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2 := by
    rw [← hiφ t, show φ t (point t (.inr i)) = Sum.elim v w (.inr i) from congrFun (hpoint t) (.inr i)]
    exact hw i
  have hr : 0 < (p:ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans pn)
  have hr1 : (p:ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ pn).le
  have hrad : ((p:ℝ)⁻¹)^(p-1) ≤ (p:ℝ)⁻¹ := by
    have htwo := (Fact.out : p.Prime).two_le
    simpa using pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ p-1 by omega)
  refine ⟨hdegP,z,hz,hexp,b,bad,hshift,hbad,hr,hr1,hrad,hpv,hu,gridRoot_pow label,?_,ha⟩
  intro t
  have hs' : ‖(p : Kv t)‖ < 1 := by rw [hpv]; exact inv_lt_one_of_one_lt₀ pn
  letI : NontriviallyNormedField (Kv t) :=
    { (inferInstance : NormedField (Kv t)) with non_trivial := ⟨(p : Kv t)⁻¹, by
        rw [norm_inv, hpv, inv_inv]; exact pn⟩ }
  exact gridTorus_receive label Q z w (fun j => (hexp j).2) (σ t) (b t.val) (hshift t)
    (embed t) (φ t) (iso t) (compat t) (point t) (fun i => congrFun (hpoint t) (.inr i))
    (Fact.out : p.Prime) hp hs' hr hr1 (hrad.trans_eq (hpv t).symm) (hu t)

end Q484.QuantTheta

