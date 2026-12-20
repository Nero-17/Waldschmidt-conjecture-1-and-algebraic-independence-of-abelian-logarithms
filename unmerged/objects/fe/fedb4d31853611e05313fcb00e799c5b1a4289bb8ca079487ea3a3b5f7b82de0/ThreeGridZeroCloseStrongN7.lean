import Q484.MixedSlots.ThreeGridRawSourceReadN6
import Q484.MixedSlots.ThreeGridZeroManyStrongN7
import Q484.MixedSlots.ThreeGridZeroBaseStrongN7
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true






open MvPolynomial Q484.Local
open Filter Topology Matrix

open Q484.Height Q484.JointCrystal Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
def threeGridZeroPhysicalCloseReadN7 {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A] {K Vars ι : Type} [Field K] [Algebra K F]
    [Fintype Vars] [Fintype ι] [Algebra K ℂ]
    (e : Multiplicative (Fin d → ZMod N) ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : F →ₐ[K] ℂ) (pp : ι → PeriodPair) (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (regular : (Fin d → Fin N) → Prop) (good : A → Prop) : Prop :=
    ∃ values : A → ι × Fin 3 → F, ∃ coords' : (Fin d → Fin N) → ι × Fin 3 → ℂ,
    (∀ x, regular x → coords' x = coords x) ∧
    (∀ x, ¬ regular x → coords' x = 0) ∧
    (∀ φ : F →ₐ[K] ℂ, ∀ γ : F ≃ₐ[K] F, (∀ z, σ (γ z) = φ z) →
      ∀ y i, φ (values y i) = coords' (residuePoint ((e.trans s).symm (threeGridAction (e.trans s) (U γ) y)).toAdd) i) ∧ ∀ φ : F →ₐ[K] ℂ,
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∃ γ : F ≃ₐ[K] F,
    (∀ z, σ (γ z) = φ z) ∧ g = U γ ∧
    let flat := fun y : A => residuePoint ((e.trans s).symm y).toAdd
    let perm := threeGridAction (e.trans s) g
    ∀ (tangent : Matrix (Fin d) (Fin d) ℂ) (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K)) (x : Vars → ℤ),
    let M := (tangent * matrix.map (eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ))))ᵀ
    ∀ (V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (r₁ r₂ : ι → Fin d → MvPolynomial Vars K) (g₂ : ι → K)
    (q : MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (hr₁ : ∀ i l, z i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ)) (r₁ i l))
    (hr₂ : ∀ i l, w i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ)) (r₂ i l))
    (hg₂ : ∀ i, algebraMap K ℂ (g₂ i) = (pp i).g₂ / 2),
    let P := fun _ : A => threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) q
    let gen := threeGridManyVectorN6 pp z w
    let p := threeGridManySpecializeN6 F x q
    ∀     (chart cut : Finset A) {keep : A → Prop}
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η scale E₀ accuracy C₁ : ℝ} {k : ℕ}
    {D B : ℕ} {ρ δ radius C₀ : ℝ}
    (hD : p.totalDegree ≤ D) (hW : 1 ≤ radius) (hz : generatorBalls gen Ω η ρ radius)
    (hm : (∑ j ∈ p.support, ‖φ (p.coeff j)‖) * radius ^ D ≤ (2 : ℝ) ^ H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (ha : 1 ≤ C₀) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (C₀ * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ bits) (hd : J + d < bits)
    (hK : 2 * Real.pi ≤ C₀)
    (hdir : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ C₀)
    (hm₃ : 3 ≤ m) (hN : N = m^k) (hJ : J ≤ m^2)
    (hbits : Real.logb 2 (m:ℝ) * ((2*d+k*d : ℕ):ℝ) + scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4) ≤ bits)
    (hmain : Real.logb 2 (m:ℝ)*((3*d : ℕ):ℝ) + H ≤ scale*(Q484.Scales.smoothR m)^C₁)
    (hk : ∀ x ∉ chart, keep x)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hgood : ∀ y, keep y → good y)
    (hmodel : ∀ a, regular a →
      let c := fun j => (gridPoint a j : ℂ)
      (∀ i, z i c ∉ (pp i).lattice) ∧ coords a = gen c),
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let raw := productJet J (fun y k => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (P y k))
    let left := (waveShear ((p.trans (productPerm d J s)).trans p.symm) (raw.submatrix p p)).map (eval (fun a => (x a : F)))
    let basis := signedColumns J (fun x : (Multiplicative (Fin d → ZMod N)) => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × Multiplicative (Fin d → ZMod N)) ℂ) (err : Matrix (JetIndex d J × Multiplicative (Fin d → ZMod N)) (JetIndex d J × Multiplicative (Fin d → ZMod N)) ℂ) (B Z : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × (Fin d → Fin N)) ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card (JetIndex d J × Multiplicative (Fin d → ZMod N)) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ (2:ℝ)^(scale*(Q484.Scales.smoothR m)^C₁)

theorem threeGridZeroActualCloseReadN7 {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A] {K Ext Vars ι : Type} [Field K] [Field Ext] [Algebra K Ext]
    [DecidableEq Ext] [Algebra Ext ℂ] [Algebra K F] [Algebra F Ext] [IsScalarTower K F Ext]
    [Fintype Vars] [Fintype ι] [Normal K F] [Normal K Ext] [Algebra K ℂ]
    (E : ι → WeierstrassCurve.Affine K)
    [IsGalois F Ext] (betti : ∀ i, CurveBetti (E i) Ext) (slot : ι → Fin 2 ↪ Fin d)
    (e : (Multiplicative (Fin d → ZMod N)) ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (aux : Fin 6 ≃ Fin 3 × Fin 2)
    (act : ∀ (g : Ext ≃ₐ[K] Ext) i (x : Fin d → ZMod N) k,
      (U (g.restrictNormal F)).val.mulVec x (slot i k) =
        ((betti i).finiteMatrix N (NeZero.ne N) g).mulVec (fun l => x (slot i l)) k)
    (hi : ∀ i, LinearIndependent ℝ ![(betti i).Λ (1,0),(betti i).Λ (0,1)])
    (param : ∀ i, threeShiftParam (E := fun _ => E i) (fun _ => betti i) (fun _ => hi i) 0)
    (σ : F →ₐ[K] ℂ) (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap F Ext a)) :
    let trip := fun i : ι => (fun _ : Fin 3 => betti i)
    let pp := fun i : ι => threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i) 0
    let coords := fun (x : Fin d → Fin N) (ij : ι × Fin 3) =>
      let i := ij.1
      threeGridVector (threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i))
        (threeShiftArgument (E := fun _ => E i) (trip i) aux)
        (threeShiftArgumentSecond aux (threeShiftPeriods (E := fun _ => E i) (trip i) (fun _ => hi i)))
        (fun k => (gridPoint (fun a => x (slot i (aux a).2)) k : ℂ)) (0,ij.2)
    let regular : (Fin d → Fin N) → Prop := fun x : Fin d → Fin N => ∀ i, ((x (slot i 0)).val : ZMod N) ≠ 0 ∨
      ((x (slot i 1)).val : ZMod N) ≠ 0
    let good := fun y : A => regular (residuePoint ((e.trans s).symm y).toAdd)
    threeGridZeroPhysicalCloseReadN7 (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
      (H := H) (bits := bits) e s U σ pp coords regular good := by
  intro trip pp coords regular good
  let T := fun (y : A) (i : ι) => ((betti i).basis N (NeZero.ne N)).symm
      (((e.trans s).symm y).toAdd (slot i 0),((e.trans s).symm y).toAdd (slot i 1))
  have ok := threeGridManyGoodN6 betti slot (e.trans s) U act
  unfold threeGridZeroPhysicalCloseReadN7
  refine threeGridZeroManyCloseReadN7 (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
    (H := H) (bits := bits) E betti slot good (fun y i => (T y i).val) ok.2.1 ok.2.2.1
    e s U ok.1 regular ok.2.2.2 coords pp ?_ ?_ σ hσ
  · intro i
    let W := ((E i).baseChange Ext).baseChange ℂ
    have ker (u : ℂ) : (betti i).exp u = 0 ↔ u ∈ (pp i).lattice := by
      change _ ↔ u ∈ ((pp i).lattice : Set ℂ)
      rw [← threeShiftPeriods_range (E := fun _ => E i) (trip i) (fun _ => hi i) 0]
      exact (betti i).exactness u
    refine trace_period_secant W (pp i) (betti i).exp ker ?_
    intro u hu
    obtain ⟨hx,_,hy⟩ := entry75LocalCoords W (betti i).exp (pp i) (param i) u hu
    exact ⟨by rw [hx.self_of_nhds.2,sub_add_cancel],hy.symm⟩
  · intro φ γ hφ y _ i
    exact threeGridManyModelN6 betti aux slot (e.trans s) U act hi param φ γ hφ y i

#print axioms threeGridZeroActualCloseReadN7
end Q484.ChartPhysical
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true






open MvPolynomial Q484.Local
open Filter Topology Matrix

open Q484.Height Q484.JointCrystal Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
theorem threeGridZeroRegularCloseReadN7 {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A] {K Ext Vars ι : Type} [Field K] [Field Ext] [Algebra K Ext]
    [DecidableEq Ext] [Algebra Ext ℂ] [Algebra K F] [Algebra F Ext] [IsScalarTower K F Ext]
    [Fintype Vars] [Fintype ι] [Normal K F] [Normal K Ext] [Algebra K ℂ]
    (E : ι → WeierstrassCurve.Affine K)
    [IsGalois F Ext] (betti : ∀ i, CurveBetti (E i) Ext) (slot : ι → Fin 2 ↪ Fin d)
    (e : (Multiplicative (Fin d → ZMod N)) ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (aux : Fin 6 ≃ Fin 3 × Fin 2)
    (act : ∀ (g : Ext ≃ₐ[K] Ext) i (x : Fin d → ZMod N) k,
      (U (g.restrictNormal F)).val.mulVec x (slot i k) =
        ((betti i).finiteMatrix N (NeZero.ne N) g).mulVec (fun l => x (slot i l)) k)
    (hi : ∀ i, LinearIndependent ℝ ![(betti i).Λ (1,0),(betti i).Λ (0,1)])
    (param : ∀ i, threeShiftParam (E := fun _ => E i) (fun _ => betti i) (fun _ => hi i) 0)
    (budget : Fintype.card ι * R^40 ≤ N^2) (σ : F →ₐ[K] ℂ) (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap F Ext a)) :
    let trip := fun i : ι => (fun _ : Fin 3 => betti i)
    let pp := fun i : ι => threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i) 0
    let coords := fun (x : Fin d → Fin N) (ij : ι × Fin 3) =>
      let i := ij.1
      threeGridVector (threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i))
        (threeShiftArgument (E := fun _ => E i) (trip i) aux)
        (threeShiftArgumentSecond aux (threeShiftPeriods (E := fun _ => E i) (trip i) (fun _ => hi i)))
        (fun k => (gridPoint (fun a => x (slot i (aux a).2)) k : ℂ)) (0,ij.2)
    let regular : (Fin d → Fin N) → Prop := fun x : Fin d → Fin N => ∀ i, ((x (slot i 0)).val : ZMod N) ≠ 0 ∨
      ((x (slot i 1)).val : ZMod N) ≠ 0
    let good := fun y : A => regular (residuePoint ((e.trans s).symm y).toAdd)
    threeGridZeroPhysicalRegularReadN7 (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
      (H := H) (bits := bits) e s U σ pp coords regular
      (threeGridManyZN6 betti aux slot) (threeGridManyWN6 betti aux slot hi) := by
  intro trip pp coords regular good
  let z := threeGridManyZN6 betti aux slot
  let w := threeGridManyWN6 betti aux slot hi
  unfold threeGridZeroPhysicalRegularReadN7
  obtain ⟨chart,hchart,hgood⟩ := threeGridChartCountN6 e s slot budget
  have result := threeGridZeroActualCloseReadN7 (Vars := Vars) (J := J) (L := L) (m := m)
    (R := R) (H := H) (bits := bits) E betti slot e s U aux act hi param σ hσ
  obtain ⟨values,c,hc,hzero,read,all⟩ := result
  refine ⟨values,c,hc,hzero,read,fun φ => ?_⟩
  obtain ⟨g,γ,hγ,hu,box⟩ := all φ
  refine ⟨g,γ,hγ,hu,?_⟩
  intro flat perm tangent matrix x M V hVM hl hr hn hm r₁ r₂ g₂ q hr₁ hr₂ hg₂ P gen p
    cut hcut' Ω η scale E₀ accuracy C₁ k D B ρ δ radius C₀ hD hw hz hmass hη hρ hδ hregion hC hcut cost hB hd hpi hdir hm₃ hN hJ hbits hmain htube
  exact box tangent matrix x V hVM hl hr hn hm z w r₁ r₂ g₂ q hr₁ hr₂ hg₂ chart cut (keep := good) hchart hcut'
    hD hw hz hmass hη hρ hδ hregion hC hcut cost hB hd hpi hdir hm₃ hN hJ hbits hmain
    (fun y => (hgood y).mp) htube (fun _ h => h) (threeGridManyRegularN6 (N := N) betti aux slot hi)
#print axioms threeGridZeroRegularCloseReadN7
end Q484.ChartPhysical
