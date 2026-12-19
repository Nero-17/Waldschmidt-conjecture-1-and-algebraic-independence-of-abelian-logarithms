import Q484.ReceivingFull.MarkedGridReady
import Q484.ReceivingFull.MarkedDyadic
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
open Q484.Scales
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

def MarkedDyadicReady {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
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
    (_ : MarkedReceivers (Ω:=Ω) E p R ep v w good C H δ Cbad mem)
    (m aux : ℕ → ℕ) (α : ℝ) (k d₀ : ℕ) : Prop :=
    ∀ᶠ j in atTop,
    let N := m j ^ k
    let J := jetOrder (m j)
    let scale := precision α (m j) (aux j)
    let radius := smoothR (m j)
    let cut := ⌈42*scale⌉₊
    let d := ⌊(m j:ℝ)*radius^(d₀+3)⌋₊
    J ≤ cut ∧ (cut:ℝ) ≤ scale*radius ∧
    (∀ b : ℝ, 1 ≤ b → 2*(cut+J)+cut+(cut+J*1) ≤ ⌊scale*radius^b⌋₊) ∧
    1 ≤ (p:ℝ)*(p:ℝ)⁻¹ ∧ 1 ≤ (p:ℝ) ∧
    let place := markedPlace (IsScalarTower.toAlgHom ℚ K L).toRingHom
    ∀ [NeZero N] (_ : ¬ p ∣ N)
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
    ∀ (β : Type) (q₀ : BoundedFrequency l (m j) → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
      (bits : ℕ) (hbits : (bits:ℝ) ≤ (m j:ℝ)*radius^(d₀+3))
      (σ₀ : F →ₐ[ℚ] ℂ) (im : F) (him : σ₀ im = Complex.I)
      (hgauss : ∀ u a, ∃ x y : ℤ, (2:F)^bits * (q₀ u).coeff a = (x:F) + (y:F)*im)
      (hdeg : ∀ u, ((q₀ u).totalDegree:ℝ) ≤ (m j:ℝ)*radius^(d₀+3)),
    let U := (Fin k × β) × BoundedFrequency l (m j)
    let freq := fun u : U => u.2
    let q := fun u : U => q₀ (freq u)
    (∀ v₀ u a, ‖embed v₀ ((q u).coeff a)‖ ≤ (2:ℝ)^bits) ∧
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
    let ε := B * (1/2:ℝ)^(cut+1) * (p:ℝ)^J
    let bound := B * (p:ℝ)^J
    let deleted : ℕ := Fintype.card (JetIndex l J) *
      (((Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad) * Nat.card Y) / N^2)
    max (ε*(p:ℝ)^J) (bound*((1/2:ℝ)^(cut+1)*(p:ℝ)^J)) ≤ (2:ℝ)^(-40*scale) ∧
    (∀ {G : Type} [Fintype G], G ≃ Y → (deleted:ℝ)*radius^31 ≤
       (Fintype.card (JetIndex l J × G):ℝ)*1) ∧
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

theorem marked_grid_dyadic_ready {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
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
    (recv : MarkedReceivers (Ω:=Ω) E p R ep v w good C H δ Cbad mem)
    {m aux : ℕ → ℕ} (h : PaperScale m aux) {α : ℝ} (hα : 0 < α)
    {k : ℕ} (hk : 2 ≤ k) (hd : 0 < δ) (hd1 : δ ≤ 1) (d₀ : ℕ) :
    MarkedDyadicReady recv m aux α k d₀ := by
  unfold MarkedDyadicReady
  have upstream := marked_grid_ready recv h hα hk hd hd1 d₀
  unfold MarkedGridReady at upstream
  filter_upwards [upstream] with j ready
  intro N J scale radius cut d
  obtain ⟨hc,hcut,hD₀,hBr,hB,grid⟩ := ready
  refine ⟨hc,hcut,hD₀,hBr,hB,?_⟩
  intro place inst hpN F expE onto ker Q hQ label hl hi ho dim l D hD τ e ιe
  intro nf fin maxpl hOver incl iso baseEq places Kv embed point
  intro β q₀ bits hbits σ₀ im him hgauss hdeg U freq q
  have hq := marked_dyadic p place σ₀ him q bits (fun u a => hgauss (freq u) a)
  exact ⟨hq,grid hpN F expE onto ker Q hQ label hl hi ho hD τ e ιe incl iso baseEq
    freq q bits hbits hq (fun u => hdeg (freq u))⟩

#print axioms marked_grid_dyadic_ready
end Q484.ReceivingFull
