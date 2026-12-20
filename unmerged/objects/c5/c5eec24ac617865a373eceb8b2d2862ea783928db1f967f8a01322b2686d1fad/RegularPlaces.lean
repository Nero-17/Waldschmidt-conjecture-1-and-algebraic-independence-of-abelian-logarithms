import Q484.QuantFull.PureTowerPlaces
import Q484.QuantFull.RegularGridClose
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

open Q484.CompareFull
set_option maxRecDepth 8192
set_option maxHeartbeats 5600000

theorem pureTowerRegularPlacesZero {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    [IsAlgClosed Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : g = 0)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∀ {n N : ℕ} [NeZero N] (_ : n = 2*g) (_ : ¬ p ∣ N)
    {T : Type} [Fintype T] [DecidableEq T]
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
      (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
      [∀ v, CharZero (Kv v)] [∀ v, CompleteSpace (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
      (embed : ∀ v, F →+* Kv v) (φ : ∀ v, Kv v →+* L)
      (point : ∀ v, Fin n ⊕ T → Kv v)
      (isom : ∀ t x, ‖φ t x‖ = ‖x‖)
      (hpoint : ∀ t j, φ t (point t j) = Sum.elim v w j)
      (hbase : ∀ t a, φ t (embed t (algebraMap K F a)) = algebraMap K L a)
      {U : Type} {m : ℕ} (freq : U → BoundedFrequency l m)
      (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
      (bits d cut J : ℕ)
      (hq : ∀ v₀ u m, ‖embed v₀ ((q u).coeff m)‖ ≤ (2:ℝ)^bits)
      (hdeg : ∀ u, (q u).totalDegree ≤ d),
    let Y := FullGrid (Fin n ⊕ T) N
    let h := mixedDirectionIndex e ιe
    let P₀ := fun u y (j : Fin l → ℕ) => mixedGridPolynomial e h C D label y cut (max J (∑ i, j i)) (q u) j
    let a₀ := fun u (x : FullGrid (Fin n ⊕ T) N) => letterCoeff (q u)
      (mixedCoordinates e h C D ((x.1.val:F)/N) (fun i => (gridBlock Q label x (i.map e)).1))
    let t := fun u y => torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
      (fun i => (pureColumnWeight e ιe (freq u) i : F))
    let a := fun u y => Q484.Mixed.jetConvolution (a₀ u y) (t u y)
    let P := fun u y => Q484.Mixed.jetConvolution (P₀ u y) (fun j => MvPolynomial.C (t u y j))
    let B := (2:ℝ)^bits * (max 1 H)^d / δ^J
    let ev := fun v₀ => (MvPolynomial.eval (point v₀)).comp (MvPolynomial.map (embed v₀))
    ∃ σ : ↥places → F →ₐ[K] L, (∀ v₀ a, φ v₀ (embed v₀ a) = σ v₀ a) ∧
    ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = ep (((j : L)/(N:L)) • v) ∧
       ∀ i, ((j • z).2.toMul i : L) = exp (((j:L)/(N:L))* w i)) ∧
    ∃ (b : Place → Fin n ⊕ T → ZMod N) (except : ↥places → Finset Y),
      (∀ v₀ : ↥places, ∀ (j:ℕ) x, receivingVector E T (σ v₀) (j • Q + label x) =
           j • z + receivingVector E T (σ v₀) (label (x + j • b v₀.val))) ∧
      (∀ (v₀ : ↥places) (x : Y),
        (∀ a : Option (Fin n ⊕ T),
          ∃ hx : (gridBlock Q label x a).1.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
          ∀ j, ‖embed v₀ (sectionValue C.U (C.coord j) (gridBlock Q label x a).1.toMul.left hx)‖ ≤ H) →
        x ∉ except v₀) ∧
      (∀ t : ↥places, ‖(p : Kv t)‖ = (p:ℝ)⁻¹) ∧
      (∀ t : ↥places, ∀ i : T, ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2) ∧
      (∀ x i, (gridRoot label x i : F)^N = 1) ∧
      (∀ (t : ↥places) (x : Y) i, embed t (gridTorus label Q x i : F) =
        exp ((((markAddEquiv (b t.val) x).1.val : Kv t) / N) * point t (.inr i)) *
        embed t (gridRoot label (markAddEquiv (b t.val) x) i : F)) ∧
      ∀ (v₀ : ↥places) u x, x ∉ except v₀ → ∀ j, (∑ i, j i) ≤ J →
       ‖embed v₀ (a u x j) - ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B * (1/2:ℝ)^(cut+1) * (p:ℝ)^J ∧
       ‖ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B * (p:ℝ)^J := by
  intro n N inst hdg hp T ft dt R F expE onto ker Q hQ label hl hi ho ep v w hs
  intro ρ fr dim l base params good C H δ D ctrl hD τ e ιe zero add hd hd1 hv bound
  intro hw Place places Kv normKv charKv compKv ultraKv embed φ point isom hpoint hbase
  intro U m freq q bits d cut J hq hdeg Y h P₀ a₀ t a P B ev
  obtain ⟨σ,iso,compat,hpt⟩ :=
    towerPlaces (K:=K) Kv embed point φ (Sum.elim v w) isom hpoint hbase
  obtain ⟨z,hz,hexp,shifts⟩ :=
    receiving_level E hM R F expE onto ker Q hQ label hl hi ho ep v w hp hs
  choose b₀ hbij hshift₀ rest using fun t : ↥places => shifts (σ t)
  let b : Place → Fin n ⊕ T → ZMod N := fun t => if ht : t ∈ places then b₀ ⟨t,ht⟩ else 0
  have he (t : ↥places) : b t.val = b₀ t := dif_pos t.property
  have hshift (t : ↥places) (j : ℕ) (x : Fin n ⊕ T → ZMod N) :
      receivingVector E T (σ t) (j • Q + label x) =
        j • z + receivingVector E T (σ t) (label (x + j • b t.val)) := by
    rw [he]
    exact (hshift₀ t j x).1
  have hiφ (t : ↥places) (x : Kv t) : ‖φ t x‖ = ‖x‖ := by
    simpa [dist_zero_right] using (iso t).dist_eq x 0
  have pn : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpv (t : ↥places) : ‖(p : Kv t)‖ = (p:ℝ)⁻¹ := by
    rw [← hiφ t, map_natCast]
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  have hu (t : ↥places) (i : T) : ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2 := by
    rw [← hiφ t, show φ t (point t (.inr i)) = Sum.elim v w (.inr i) from congrFun (hpt t) (.inr i)]
    exact hw i
  have hr : 0 < (p:ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans pn)
  have hr1 : (p:ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ pn).le
  have hrad : ((p:ℝ)⁻¹)^(p-1) ≤ (p:ℝ)⁻¹ := by
    have htwo := (Fact.out : p.Prime).two_le
    simpa using pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ p-1 by omega)
  let ok := fun (v₀ : ↥places) (x : Y) => ∀ a : Option (Fin n ⊕ T),
    ∃ hx : (gridBlock Q label x a).1.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
    ∀ j, ‖embed v₀ (sectionValue C.U (C.coord j) (gridBlock Q label x a).1.toMul.left hx)‖ ≤ H
  let except := fun t => Finset.univ.filter (fun x : Y => ¬ ok t x)
  refine ⟨σ,compat,z,hz,hexp,b,except,hshift,?_,hpv,hu,gridRoot_pow label,?_,?_⟩
  · exact fun _ _ hx hmem => (Finset.mem_filter.mp hmem).2 hx
  · intro t
    have hs' : ‖(p : Kv t)‖ < 1 := by rw [hpv]; exact inv_lt_one_of_one_lt₀ pn
    letI : NontriviallyNormedField (Kv t) :=
      { (inferInstance : NormedField (Kv t)) with non_trivial := ⟨(p : Kv t)⁻¹, by
          rw [norm_inv, hpv, inv_inv]; exact pn⟩ }
    exact gridTorus_receive label Q z w (fun j => (hexp j).2) (σ t) (b t.val) (hshift t)
      (embed t) (φ t) (iso t) (compat t) (point t) (fun i => congrFun (hpt t) (.inr i))
      (Fact.out : p.Prime) hp hs' hr hr1 (hrad.trans_eq (hpv t).symm) (hu t)
  
  · intro v₀ u x hx j hj
    have hg' : ok v₀ x := by
      by_contra hno
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hno⟩)
    refine pureColumnReceive e ιe (freq u) label (b v₀.val) x (embed v₀) (point v₀)
      (Fact.out : p.Prime) (hpv v₀) (a₀ u x) (P₀ u (markAddEquiv (b v₀.val) x))
      (J:=J) (ε:=B*(1/2:ℝ)^(cut+1)) (H:=B) ?_ j hj
    intro k hk
    have hcoord (i : Option (Fin n ⊕ T)) :
        ∃ hxi : (gridBlock Q label x i).1.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
        ∀ r, ‖σ v₀ (sectionValue C.U (C.coord r) (gridBlock Q label x i).1.toMul.left hxi)‖ ≤ H := by
      obtain ⟨hxi,hc⟩ := hg' i
      refine ⟨hxi,fun r => ?_⟩
      rw [← compat, isom]
      exact hc r
    have ht : ‖(x.1.val : L)/N‖ ≤ 1 := by
      have hN : ‖(N : L)‖ = ‖(N : ℚ_[p])‖ := by
        simpa only [map_natCast] using norm_algebraMap' L (N : ℚ_[p])
      have hu' : ‖(N : ℚ_[p])‖ = 1 :=
        Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
      rw [norm_div,hN,hu',div_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _
    have hq' (d₀) : ‖σ v₀ ((q u).coeff d₀)‖ ≤ (2:ℝ)^bits := by
      rw [← compat, isom]
      exact hq v₀ u d₀
    have hclose := regularGridClose ctrl hD τ (σ v₀) e h label Q z (b v₀.val) (Sum.elim v w)
      zero (fun j => (hexp j).1) (hshift v₀) add hd hd1 hv x ht hcoord (q u) hq' cut J k hk
    have he (g : MvPolynomial (Fin n ⊕ T) F) :
        φ v₀ (ev v₀ g) = eval (Sum.elim v w) (MvPolynomial.map (σ v₀).toRingHom g) := by
      have hc : (φ v₀).comp (embed v₀) = (σ v₀).toRingHom := RingHom.ext (compat v₀)
      have hpt : φ v₀ ∘ point v₀ = Sum.elim v w := funext (hpoint v₀)
      rw [show ev v₀ g = eval (point v₀) (MvPolynomial.map (embed v₀) g) by rfl,
        MvPolynomial.eval_map, MvPolynomial.eval_map, eval₂_comp_left, hc, hpt]
    have hle : (2:ℝ)^bits * (max 1 H) ^ (q u).totalDegree / δ ^ J ≤ B :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_max_left 1 H) (hdeg u)) (by positivity)) (by positivity)
    change ‖embed v₀ (a₀ u x k) - ev v₀ (P₀ u (markAddEquiv (b v₀.val) x) k)‖ ≤ _ ∧
      ‖ev v₀ (P₀ u (markAddEquiv (b v₀.val) x) k)‖ ≤ _
    unfold P₀
    rw [max_eq_left hk]
    constructor
    · rw [← isom v₀, map_sub, he, compat]
      exact hclose.1.trans (mul_le_mul_of_nonneg_right hle (by positivity))
    · rw [← isom v₀, he]
      exact hclose.2.trans hle
end Q484.QuantTheta
