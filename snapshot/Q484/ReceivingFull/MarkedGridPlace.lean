import Q484.ReceivingFull.MixedReceivingFailure
import Q484.QuantFull.PureTowerPlaces
open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain
open Q484.QuantTheta
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.Projection Q484.AddChange Filter Topology
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open Q484.CompareFull
def MarkedGridPlace {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    [IsAlgClosed L] [CompleteSpace L] [IsUltrametricDist L]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    {R : E.points × Additive (T → Kˣ)}
    {ep : (Fin n → L) → E.ambientPoints L} {v : Fin n → L} {w : T → L}
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {C : RegularChart E.total base ρ} {H δ : ℝ} {Cbad : ℕ}
    {mem : ∀ i, Sum.elim v w i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K L))}
    (_ : MarkedReceivers (Ω:=Ω) E p R ep v w good C H δ Cbad mem) : Prop :=
    let place := markedPlace (IsScalarTower.toAlgHom ℚ K L).toRingHom
    ∀ {N : ℕ} [NeZero N] (_ : ¬ p ∣ N)
    (F : IntermediateField K Ω)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    {dim l : ℕ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ)
    (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

      [NumberField F] [FiniteDimensional K F]
      [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (incl : ∀ t, ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K L)) →+* receiveField F p place t)
      (iso : ∀ t, Isometry (incl t))
      (baseEq : ∀ t a, incl t (groundMap p (IsScalarTower.toAlgHom ℚ K L) a) =
        algebraMap F (receiveField F p place t) (algebraMap K F a)),
    let places := primesOverFinset place (𝓞 F)
    let Kv := fun t : ↥places => receiveField F p place t
    let embed := fun t => algebraMap F (Kv t)
    let point := fun t i => incl t ⟨Sum.elim v w i,mem i⟩
    ∀ {U : Type} {m : ℕ} (freq : U → BoundedFrequency l m)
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
    (∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ 2*(cut+J)+cut) ∧
    ∃ (σ : ↥places → F →ₐ[K] L) (lift : ∀ t, Kv t →+* L),
      (∀ t, Isometry (lift t)) ∧ (∀ t a, lift t (embed t a) = σ t a) ∧
      (∀ t, lift t ∘ point t = Sum.elim v w) ∧ (∀ t z, lift t (incl t z) = z.val) ∧
    ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = ep (((j : L)/(N:L)) • v) ∧
       ∀ i, ((j • z).2.toMul i : L) = exp (((j:L)/(N:L))* w i)) ∧
    ∃ (b : Ideal (𝓞 F) → Fin n ⊕ T → ZMod N) (except : ↥places → Finset Y),
      (∀ v₀ : ↥places, ∀ (j:ℕ) x, receivingVector E T (σ v₀) (j • Q + label x) =
           j • z + receivingVector E T (σ v₀) (label (x + j • b v₀.val))) ∧
      (∀ v₀, (except v₀).card * N^2 ≤ (Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad) * Nat.card Y) ∧
      (∀ t : ↥places, ∀ _ : U, Fintype.card (JetIndex l J) * (except t).card ≤
        Fintype.card (JetIndex l J) * (((Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad) * Nat.card Y) / N^2)) ∧
      (∀ x : Y, x.1.val ≤ N) ∧
      (0 < (p:ℝ)⁻¹) ∧ (p:ℝ)⁻¹ ≤ 1 ∧ ((p:ℝ)⁻¹)^(p-1) ≤ (p:ℝ)⁻¹ ∧
      (∀ t : ↥places, ‖(p : Kv t)‖ = (p:ℝ)⁻¹) ∧
      (∀ t : ↥places, ∀ i : T, ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2) ∧
      (∀ x i, (gridRoot label x i : F)^N = 1) ∧
      (∀ (t : ↥places) (x : Y) i, embed t (gridTorus label Q x i : F) =
        exp ((((markAddEquiv (b t.val) x).1.val : Kv t) / N) * point t (.inr i)) *
        embed t (gridRoot label (markAddEquiv (b t.val) x) i : F)) ∧
      ∀ (v₀ : ↥places) u x, x ∉ except v₀ → ∀ j, (∑ i, j i) ≤ J →
       ‖embed v₀ (a u x j) - ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B * (1/2:ℝ)^(cut+1) * (p:ℝ)^J ∧
       ‖ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B * (p:ℝ)^J

theorem marked_grid_place {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    [IsAlgClosed L] [CompleteSpace L] [IsUltrametricDist L]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    {R : E.points × Additive (T → Kˣ)}
    {ep : (Fin n → L) → E.ambientPoints L} {v : Fin n → L} {w : T → L}
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {C : RegularChart E.total base ρ} {H δ : ℝ} {Cbad : ℕ}
    {mem : ∀ i, Sum.elim v w i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K L))}
    (recv : MarkedReceivers (Ω:=Ω) E p R ep v w good C H δ Cbad mem) :
    MarkedGridPlace recv := by
  unfold MarkedGridPlace
  intro place N inst hpN F expE onto ker Q hQ label hl hi ho dim l D hD τ e ιe
  intro nf fin maxpl hOver incl iso baseEq places Kv embed point
  intro U m freq q bits d cut J hq hdeg Y h P₀ a₀ t a P B ev
  obtain ⟨σ,lift,hiso,compat,hpt,hclosure,allQ⟩ :=
    recv hpN F expE onto ker Q hQ label hl hi ho hD τ e ιe incl iso baseEq
  obtain ⟨hdegP,z,hz,hexp,b,bad,hshift,hbad,hr,hr1,hrad,hpv,hu,hζ,hy,ha⟩ :=
    allQ q bits d cut J hq hdeg
  refine ⟨?_,σ,lift,hiso,compat,hpt,hclosure,z,hz,hexp,b,bad,hshift,hbad,?_,fun x => x.1.isLt.le,
    hr,hr1,hrad,hpv,hu,hζ,hy,?_⟩
  · intro u y j hj
    exact pureColumn_degree e ιe (freq u) label y (P₀ u y) (hdegP u y) j hj
  · intro v₀ _
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (pow_pos (NeZero.pos N) 2)).mpr (hbad v₀))
  · intro v₀ u x hx j hj
    exact pureColumnReceive e ιe (freq u) label (b v₀.val) x (embed v₀) (point v₀)
      (Fact.out : p.Prime) (hpv v₀) (a₀ u x) (P₀ u (markAddEquiv (b v₀.val) x))
      (ha v₀ u x hx) j hj

#print axioms marked_grid_place
end Q484.ReceivingFull
