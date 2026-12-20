import Q484.MixedSlots.ThreeGridPlaceDescentN7
import Q484.MixedSlots.ThreeGridRegularCloseN6
namespace Q484.ChartPhysical
open Q484.Crystal WeierstrassCurve.Affine
def threeGridPlaceDataN7 {K Ext ι : Type} [Field K] [Field Ext] [Algebra K Ext]
    [DecidableEq Ext] (F : Type) [Field F] [Algebra K F] [Algebra F Ext]
    (E : ι → WeierstrassCurve.Affine K) (N : ℕ) : Prop :=
    ∃ a : ∀ i, Point ((E i).baseChange Ext) → Bool → F,
      (∀ i P, N • P = 0 → ∀ b, algebraMap F Ext (a i P b) = affineCoords _ P b) ∧
      (∀ i T, N • T = 0 → T ≠ 0 → ∀ P, N • P = 0 → P ≠ 0 → P ≠ T → P ≠ -T →
        a i P false ≠ a i T false) ∧
      ∀ (H : Type) [Field H] [Algebra K H] [DecidableEq H]
        (j : Ext →ₐ[K] H) (ψ : F →ₐ[K] H),
        (∀ c, j (algebraMap F Ext c) = ψ c) →
        ∀ i, ∃ g : Point ((E i).baseChange Ext) →+ Point ((E i).baseChange H),
          Function.Injective g ∧ ∀ P, N • P = 0 →
          ψ (a i P false) = affineCoords _ (g P) false ∧
          ψ (a i P true) = affineCoords _ (g P) true
end Q484.ChartPhysical
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
variable {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

open MvPolynomial Q484.Local
open Filter Topology Matrix

open Q484.Height Q484.JointCrystal Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
theorem threeGridDescentBoxReadN7 {K Ext Vars ι : Type} [Field K] [Field Ext] [Algebra K Ext]
    [DecidableEq Ext] [Algebra Ext ℂ] [Algebra K F] [Algebra F Ext] [IsScalarTower K F Ext]
    [Normal K F] [Algebra K ℂ]
    (E : ι → WeierstrassCurve.Affine K)
    [IsGalois F Ext] (betti : ∀ i, CurveBetti (E i) Ext) (slot : ι → Fin 2 ↪ Fin d)
    (good : A → Prop) (T : ∀ y : A, ∀ i, Point ((E i).baseChange Ext))
    (ht : ∀ y, good y → ∀ i, N • T y i = 0)
    (nt : ∀ y, good y → ∀ i, T y i ≠ 0)
    (e : G ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ (g : Ext ≃ₐ[K] Ext) i, (U (g.restrictNormal F)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix N (NeZero.ne N) g)
    (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ : F ≃ₐ[K] F, ∀ y, good y ↔
      regular (residuePoint ((e.trans s).symm (threeGridAction (e.trans s) (U γ) y)).toAdd))
    (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (sec : ∀ i, ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    (model : ∀ (φ : F →+* ℂ) (γ : F ≃ₐ[K] F),
      (∀ c, algebraMap Ext ℂ (algebraMap F Ext (γ c)) = φ c) →
      ∀ y, good y → ∀ i,
      let W := ((E i).baseChange Ext).baseChange ℂ
      ∃ (g : Ext ≃ₐ[K] Ext) (z : Point ((E i).baseChange Ext) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ c, algebraMap Ext ℂ (g (algebraMap F Ext c)) = φ c) ∧
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.a₃) ∧
      v.val = N • z (T y i) ∧
      ∀ j, coords (residuePoint ((e.trans s).symm (threeGridAction (e.trans s) (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (T y i)),
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j)
    (σ : F →ₐ[K] ℂ) (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap F Ext a)) :
    threeGridPlaceDataN7 (Ext := Ext) F E N ∧
    ∃ values : A → ι × Fin 3 → F, ∃ coords' : (Fin d → Fin N) → ι × Fin 3 → ℂ,
    (∀ x, regular x → coords' x = coords x) ∧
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
    (P : A → (Fin d → ℕ) → MvPolynomial Vars (MvPolynomial (ι × Fin 3) K))
    (chart cut : Finset A) {keep : A → Prop}
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    {α : Type} (p : MvPolynomial α F) (gen : (Fin d → ℂ) → α → ℂ)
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
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (hk : ∀ x ∉ chart, keep x)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hg : ∀ y, keep y → 3 * η ≤ Metric.infDist (gridPoint (flat (perm y))) Ωᶜ →
      let c := fun j => (gridPoint (flat (perm y)) j : ℂ)
      AnalyticAt ℂ (conjugatePolynomial φ.toRingHom p gen) c ∧ ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
        HasSum (fun k => eval₂Hom (eval₂Hom (algebraMap K ℂ) (coords' (flat (perm y))))
          (fun a => (x a : ℂ)) (P y k) * ∏ i, z i ^ k i) (conjugatePolynomial φ.toRingHom p gen (c + ∑ i, z i • symbolDirections M i))),
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let raw := productJet J (fun y k => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (P y k))
    let left := (waveShear ((p.trans (productPerm d J s)).trans p.symm) (raw.submatrix p p)).map (eval (fun a => (x a : F)))
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  obtain ⟨a,ha,hsep,hall⟩ := threeGridPlaceDescentN7 betti slot U hU
  obtain ⟨values,c,hc,read⟩ := threeGridBetaChartN6 E (fun i => (betti i).ha N (NeZero.ne N))
    a ha good T ht nt
    (e.trans s) U regular preserve coords pp sec model σ hσ
  refine ⟨⟨a,ha,hsep,hall⟩,values,c,hc,read,fun φ => ?_⟩
  exact threeGridRetainedN6 (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
    (H := H) (bits := bits) σ φ U e s values c (read φ)

#print axioms threeGridDescentBoxReadN7
end Q484.ChartPhysical



namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
variable {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

open MvPolynomial Q484.Local
open Filter Topology Matrix

open Q484.Height Q484.JointCrystal Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
theorem threeGridManyBoxReadN7 {K Ext Vars ι : Type} [Field K] [Field Ext] [Algebra K Ext]
    [DecidableEq Ext] [Algebra Ext ℂ] [Algebra K F] [Algebra F Ext] [IsScalarTower K F Ext]
    [Fintype Vars] [Fintype ι] [Normal K F] [Algebra K ℂ]
    (E : ι → WeierstrassCurve.Affine K)
    [IsGalois F Ext] (betti : ∀ i, CurveBetti (E i) Ext) (slot : ι → Fin 2 ↪ Fin d)
    (good : A → Prop) (T : ∀ y : A, ∀ i, Point ((E i).baseChange Ext))
    (ht : ∀ y, good y → ∀ i, N • T y i = 0)
    (nt : ∀ y, good y → ∀ i, T y i ≠ 0)
    (e : G ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ (g : Ext ≃ₐ[K] Ext) i, (U (g.restrictNormal F)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix N (NeZero.ne N) g)
    (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ : F ≃ₐ[K] F, ∀ y, good y ↔
      regular (residuePoint ((e.trans s).symm (threeGridAction (e.trans s) (U γ) y)).toAdd))
    (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (sec : ∀ i, ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    (model : ∀ (φ : F →+* ℂ) (γ : F ≃ₐ[K] F),
      (∀ c, algebraMap Ext ℂ (algebraMap F Ext (γ c)) = φ c) →
      ∀ y, good y → ∀ i,
      let W := ((E i).baseChange Ext).baseChange ℂ
      ∃ (g : Ext ≃ₐ[K] Ext) (z : Point ((E i).baseChange Ext) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ c, algebraMap Ext ℂ (g (algebraMap F Ext c)) = φ c) ∧
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.a₃) ∧
      v.val = N • z (T y i) ∧
      ∀ j, coords (residuePoint ((e.trans s).symm (threeGridAction (e.trans s) (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (T y i)),
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j)
    (σ : F →ₐ[K] ℂ) (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap F Ext a)) :
    threeGridPlaceDataN7 (Ext := Ext) F E N ∧
    ∃ values : A → ι × Fin 3 → F, ∃ coords' : (Fin d → Fin N) → ι × Fin 3 → ℂ,
    (∀ x, regular x → coords' x = coords x) ∧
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
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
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
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (hk : ∀ x ∉ chart, keep x)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hgood : ∀ y, keep y → good y)
    (hmodel : ∀ a, regular a →
      let c := fun j => (gridPoint a j : ℂ)
      (∀ i, z i c ∉ (pp i).lattice) ∧ coords a = gen c),
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let raw := productJet J (fun y k => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (P y k))
    let left := (waveShear ((p.trans (productPerm d J s)).trans p.symm) (raw.submatrix p p)).map (eval (fun a => (x a : F)))
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  obtain ⟨hplace,values,c,hc,read,all⟩ := threeGridDescentBoxReadN7 (Vars := Vars) (J := J) (L := L)
    (m := m) (R := R) (H := H) (bits := bits) E betti slot good T ht nt e s U hU regular preserve coords pp sec model σ hσ
  refine ⟨hplace,values,c,hc,read,fun φ => ?_⟩
  obtain ⟨g,γ,hγ,rfl,box⟩ := all φ
  refine ⟨U γ,γ,hγ,rfl,?_⟩
  intro flat perm tangent matrix x M V hVM hl hr hn hm z w r₁ r₂ g₂ q hr₁ hr₂ hg₂ P gen p
    chart cut keep hchart hcut' Ω η ε W D B ρ δ radius C₀ hD hw hz hmass hη hρ hδ hregion hC hcut cost hB hd hpi hdir hε hW hk htube hgood hmodel
  refine box tangent matrix x V hVM hl hr hn hm P chart cut (keep := keep) hchart hcut'
    p gen hD hw hz hmass hη hρ hδ hregion hC hcut cost hB hd hpi hdir hε hW hk htube ?_
  intro y hy _
  have hreg : regular (flat (perm y)) := (preserve γ y).mp (hgood y hy)
  obtain ⟨hp,hv⟩ := hmodel _ hreg
  exact threeGridManySeriesN6 pp z w M _ hp r₁ r₂ g₂ x φ q hr₁ hr₂ hg₂ _ ((hc _ hreg).trans hv)

#print axioms threeGridManyBoxReadN7
end Q484.ChartPhysical

namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
variable {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

open MvPolynomial Q484.Local
open Filter Topology Matrix

open Q484.Height Q484.JointCrystal Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
private theorem manyClosePowReadN7 {v t a : ℝ} {b : ℕ} (hv : 0 ≤ v)
    (hv' : v ≤ 2 ^ a) (hb : a + t ≤ b) :
    v * (1/2:ℝ)^b ≤ (2:ℝ)^(-t) := by
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_right hv' (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)


private theorem manyGridPowReadN7 (m a : ℕ) (hm : 3 ≤ m) :
    (m:ℝ)^a ≤ (2:ℝ)^(Real.logb 2 (m:ℝ)*(a:ℝ)) := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hp]

theorem threeGridManyCloseReadN7 {K Ext Vars ι : Type} [Field K] [Field Ext] [Algebra K Ext]
    [DecidableEq Ext] [Algebra Ext ℂ] [Algebra K F] [Algebra F Ext] [IsScalarTower K F Ext]
    [Fintype Vars] [Fintype ι] [Normal K F] [Algebra K ℂ]
    (E : ι → WeierstrassCurve.Affine K)
    [IsGalois F Ext] (betti : ∀ i, CurveBetti (E i) Ext) (slot : ι → Fin 2 ↪ Fin d)
    (good : A → Prop) (T : ∀ y : A, ∀ i, Point ((E i).baseChange Ext))
    (ht : ∀ y, good y → ∀ i, N • T y i = 0)
    (nt : ∀ y, good y → ∀ i, T y i ≠ 0)
    (e : G ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ (g : Ext ≃ₐ[K] Ext) i, (U (g.restrictNormal F)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix N (NeZero.ne N) g)
    (regular : (Fin d → Fin N) → Prop)
    (preserve : ∀ γ : F ≃ₐ[K] F, ∀ y, good y ↔
      regular (residuePoint ((e.trans s).symm (threeGridAction (e.trans s) (U γ) y)).toAdd))
    (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (sec : ∀ i, ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w)
    (model : ∀ (φ : F →+* ℂ) (γ : F ≃ₐ[K] F),
      (∀ c, algebraMap Ext ℂ (algebraMap F Ext (γ c)) = φ c) →
      ∀ y, good y → ∀ i,
      let W := ((E i).baseChange Ext).baseChange ℂ
      ∃ (g : Ext ≃ₐ[K] Ext) (z : Point ((E i).baseChange Ext) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ c, algebraMap Ext ℂ (g (algebraMap F Ext c)) = φ c) ∧
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.a₃) ∧
      v.val = N • z (T y i) ∧
      ∀ j, coords (residuePoint ((e.trans s).symm (threeGridAction (e.trans s) (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (T y i)),
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j)
    (σ : F →ₐ[K] ℂ) (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap F Ext a)) :
    threeGridPlaceDataN7 (Ext := Ext) F E N ∧
    ∃ values : A → ι × Fin 3 → F, ∃ coords' : (Fin d → Fin N) → ι × Fin 3 → ℂ,
    (∀ x, regular x → coords' x = coords x) ∧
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
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ (2:ℝ)^(scale*(Q484.Scales.smoothR m)^C₁) := by


  obtain ⟨hplace,values,c,hc,read,all⟩ := threeGridManyBoxReadN7 (Vars := Vars) (J := J) (L := L)
    (m := m) (R := R) (H := H) (bits := bits) E betti slot good T ht nt e s U hU regular preserve coords pp sec model σ hσ
  refine ⟨hplace,values,c,hc,read,fun φ => ?_⟩
  obtain ⟨g,γ,hγ,rfl,box⟩ := all φ
  refine ⟨U γ,γ,hγ,rfl,?_⟩
  intro flat perm tangent matrix x M V hVM hl hr hn hm z w r₁ r₂ g₂ q hr₁ hr₂ hg₂ P gen p
    chart cut keep hchart hcut' Ω η scale E₀ accuracy C₁ k D B ρ δ radius C₀ hD hw hz hmass hη hρ hδ hregion hC hcut cost hB hd hpi hdir hm₃ hN hJ hbits hmain hk htube hgood hmodel
  have hcard : Fintype.card X ≤ m^(2*d+k*d) := by
    rw [Fintype.card_prod, Fintype.card_congr (Multiplicative.toAdd : G ≃ (Fin d → ZMod N)),
      Fintype.card_fun, ZMod.card, Fintype.card_fin, hN, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul_right _ ((Q484.Scales.coordinate_jet_bound d J).trans (Nat.pow_le_pow_left hJ d))
  have he := manyClosePowReadN7 (v := (Fintype.card X:ℝ)) (by positivity)
    (le_trans (by exact_mod_cast hcard : (Fintype.card X:ℝ) ≤ (m:ℝ)^(2*d+k*d)) (manyGridPowReadN7 m _ hm₃)) hbits
  have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm₃
  have hbase : 2*(m:ℝ)^2+1 ≤ (m:ℝ)^3 := by
    nlinarith [sq_nonneg ((m:ℝ)-1), mul_le_mul_of_nonneg_right h3 (sq_nonneg (m:ℝ))]
  have hcount := pow_le_pow_left₀ (by positivity) hbase d
  rw [← pow_mul] at hcount
  have hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ (2:ℝ)^(scale*(Q484.Scales.smoothR m)^C₁) := by
    refine (mul_le_mul_of_nonneg_right (hcount.trans (manyGridPowReadN7 m _ hm₃)) (by positivity : (0:ℝ) ≤ 2^H)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hmain
  exact box tangent matrix x V hVM hl hr hn hm z w r₁ r₂ g₂ q hr₁ hr₂ hg₂ chart cut (keep := keep) hchart hcut'
    hD hw hz hmass hη hρ hδ hregion hC hcut cost hB hd hpi hdir he hW hk htube hgood hmodel
#print axioms threeGridManyCloseReadN7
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
def threeGridPhysicalCloseReadN7 {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A] {K Vars ι : Type} [Field K] [Algebra K F] (placeData : Prop)
    [Fintype Vars] [Fintype ι] [Algebra K ℂ]
    (e : Multiplicative (Fin d → ZMod N) ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : F →ₐ[K] ℂ) (pp : ι → PeriodPair) (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (regular : (Fin d → Fin N) → Prop) (good : A → Prop) : Prop :=
    placeData ∧
    ∃ values : A → ι × Fin 3 → F, ∃ coords' : (Fin d → Fin N) → ι × Fin 3 → ℂ,
    (∀ x, regular x → coords' x = coords x) ∧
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

theorem threeGridActualCloseReadN7 {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A] {K Ext Vars ι : Type} [Field K] [Field Ext] [Algebra K Ext]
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
    threeGridPhysicalCloseReadN7 (threeGridPlaceDataN7 (Ext := Ext) F E N) (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
      (H := H) (bits := bits) e s U σ pp coords regular good := by
  intro trip pp coords regular good
  let T := fun (y : A) (i : ι) => ((betti i).basis N (NeZero.ne N)).symm
      (((e.trans s).symm y).toAdd (slot i 0),((e.trans s).symm y).toAdd (slot i 1))
  have ok := threeGridManyGoodN6 betti slot (e.trans s) U act
  unfold threeGridPhysicalCloseReadN7
  refine threeGridManyCloseReadN7 (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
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

#print axioms threeGridActualCloseReadN7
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
def threeGridPhysicalRegularReadN7 {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A] {K Vars ι : Type} [Field K] [Algebra K F] (placeData : Prop)
    [Fintype Vars] [Fintype ι] [Algebra K ℂ]
    (e : Multiplicative (Fin d → ZMod N) ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : F →ₐ[K] ℂ) (pp : ι → PeriodPair) (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (regular : (Fin d → Fin N) → Prop) (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ) : Prop :=
    placeData ∧
    ∃ values : A → ι × Fin 3 → F, ∃ coords' : (Fin d → Fin N) → ι × Fin 3 → ℂ,
    (∀ x, regular x → coords' x = coords x) ∧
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
,
    ∀ (r₁ r₂ : ι → Fin d → MvPolynomial Vars K) (g₂ : ι → K)
    (q : MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (hr₁ : ∀ i l, z i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ)) (r₁ i l))
    (hr₂ : ∀ i l, w i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ)) (r₂ i l))
    (hg₂ : ∀ i, algebraMap K ℂ (g₂ i) = (pp i).g₂ / 2),
    let P := fun _ : A => threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) q
    let gen := threeGridManyVectorN6 pp z w
    let p := threeGridManySpecializeN6 F x q
    ∀     (cut : Finset A)
    (ht : cut.card * R^40 ≤ Fintype.card A)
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

    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
,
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

theorem threeGridRegularCloseReadN7 {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A] {K Ext Vars ι : Type} [Field K] [Field Ext] [Algebra K Ext]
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
    threeGridPhysicalRegularReadN7 (threeGridPlaceDataN7 (Ext := Ext) F E N) (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
      (H := H) (bits := bits) e s U σ pp coords regular
      (threeGridManyZN6 betti aux slot) (threeGridManyWN6 betti aux slot hi) := by
  intro trip pp coords regular good
  let z := threeGridManyZN6 betti aux slot
  let w := threeGridManyWN6 betti aux slot hi
  unfold threeGridPhysicalRegularReadN7
  obtain ⟨chart,hchart,hgood⟩ := threeGridChartCountN6 e s slot budget
  have result := threeGridActualCloseReadN7 (Vars := Vars) (J := J) (L := L) (m := m)
    (R := R) (H := H) (bits := bits) E betti slot e s U aux act hi param σ hσ
  obtain ⟨hplace,values,c,hc,read,all⟩ := result
  refine ⟨hplace,values,c,hc,read,fun φ => ?_⟩
  obtain ⟨g,γ,hγ,hu,box⟩ := all φ
  refine ⟨g,γ,hγ,hu,?_⟩
  intro flat perm tangent matrix x M V hVM hl hr hn hm r₁ r₂ g₂ q hr₁ hr₂ hg₂ P gen p
    cut hcut' Ω η scale E₀ accuracy C₁ k D B ρ δ radius C₀ hD hw hz hmass hη hρ hδ hregion hC hcut cost hB hd hpi hdir hm₃ hN hJ hbits hmain htube
  exact box tangent matrix x V hVM hl hr hn hm z w r₁ r₂ g₂ q hr₁ hr₂ hg₂ chart cut (keep := good) hchart hcut'
    hD hw hz hmass hη hρ hδ hregion hC hcut cost hB hd hpi hdir hm₃ hN hJ hbits hmain
    (fun y => (hgood y).mp) htube (fun _ h => h) (threeGridManyRegularN6 (N := N) betti aux slot hi)
#print axioms threeGridRegularCloseReadN7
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

variable {d N J m L H bits R k sz : ℕ} [NeZero N] {F K Vars ι W : Type}
    [Field F] [Field K] [Algebra K F] [Fintype Vars] [Fintype ι] [Algebra K ℂ]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem threeGridRawSourceReadN7 (placeData : Prop)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : F →ₐ[K] ℂ) (pp : ι → PeriodPair) (coords : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (regular : (Fin d → Fin N) → Prop) (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (base : threeGridPhysicalRegularReadN7 placeData (Vars := Vars) (J := J) (m := m) (L := L)
      (H := H) (bits := bits) (R := R) (Equiv.refl G) (Equiv.refl G) U σ pp coords regular z w)
    (tangent : Matrix (Fin d) (Fin d) ℂ) (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K))
    (htan : tangent.det ≠ 0)
    (hdet : ∀ x, (matrix.map (eval₂Hom (algebraMap K ℂ) x)).det = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (r₁ r₂ : ι → Fin d → MvPolynomial Vars K) (g₂ : ι → K)
    (q : W → MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (hg₂ : ∀ i, algebraMap K ℂ (g₂ i) = (pp i).g₂ / 2)
    (cut : Finset G) (ht : cut.card * R^40 ≤ Fintype.card G)
    {Ω : Set (Fin d → ℝ)} {η scale E₀ accuracy C₁ : ℝ}
    {D B : ℕ} {ρ δ radius C₀ : ℝ}
    (hw : 1 ≤ radius) (hz : generatorBalls (threeGridManyVectorN6 pp z w) Ω η ρ radius)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (ha : 1 ≤ C₀) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (C₀ * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ bits) (hd : J + d < bits) (hK : 2 * Real.pi ≤ C₀)
    (hm₃ : 3 ≤ m) (hN : N = m^k) (hJ : J ≤ m^2)
    (hbits : Real.logb 2 (m:ℝ) * ((2*d+k*d : ℕ):ℝ) + scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4) ≤ bits)
    (hmain : Real.logb 2 (m:ℝ)*((3*d : ℕ):ℝ) + H ≤ scale*(Q484.Scales.smoothR m)^C₁)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (residuePoint x.toAdd)) Ωᶜ)
    (data : ∀ (i : Vars → Fin sz),
      let x := fun a => ((i a).val : ℤ)
      let ev := eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ))
      let M := (tangent * matrix.map ev)ᵀ
      (∀ i l, z i (symbolDirections M l) = ev (r₁ i l)) ∧
      (∀ i l, w i (symbolDirections M l) = ev (r₂ i l)) ∧
      (∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ C₀) ∧
      ∀ t (φ : F →ₐ[K] ℂ), let p := threeGridManySpecializeN6 F x (q t); p.totalDegree ≤ D ∧ (∑ j ∈ p.support, ‖φ (p.coeff j)‖) * radius ^ D ≤ (2 : ℝ) ^ H) :
    placeData ∧
    ∃ values : G → ι × Fin 3 → F,
    ∃ c : (Fin d → Fin N) → ι × Fin 3 → ℂ,
    (∀ x, regular x → c x = coords x) ∧
    (∀ φ : F →ₐ[K] ℂ, ∀ γ : F ≃ₐ[K] F, (∀ z, σ (γ z) = φ z) →
      ∀ y i, φ (values y i) = c (residuePoint ((U γ).val.mulVec y.toAdd)) i) ∧
    let raw := fun t => productJet J (fun y a => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y))
      (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a))
    (∀ t (x : Vars → F), (raw t).map (eval x) =
      productJet J (fun y a => eval x (MvPolynomial.map (eval₂Hom (algebraMap K F) (values y))
        (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a)))) ∧
    ∀ φ : F →ₐ[K] ℂ, ∃ γ : F ≃ₐ[K] F, (∀ z, σ (γ z) = φ z) ∧
    let g := U γ
    ∀ (i : Vars → Fin sz) (t : W),
    let x := fun a => ((i a).val : ℤ)
    let M := (tangent * matrix.map (eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ))))ᵀ
    let left := (raw t).map (eval (fun a => (x a : F)))
    let basis := signedColumns J (fun x : (Multiplicative (Fin d → ZMod N)) => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × Multiplicative (Fin d → ZMod N)) ℂ) (err : Matrix (JetIndex d J × Multiplicative (Fin d → ZMod N)) (JetIndex d J × Multiplicative (Fin d → ZMod N)) ℂ) (B Z : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × (Fin d → Fin N)) ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card (JetIndex d J × Multiplicative (Fin d → ZMod N)) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ (2:ℝ)^(scale*(Q484.Scales.smoothR m)^C₁) := by
  obtain ⟨hplace,values,c,hc,read,all⟩ := base
  refine ⟨hplace,values,c,hc,read,?_⟩
  intro raw
  constructor
  · intro t x
    ext i j
    simp only [raw, Matrix.map_apply, productJet, shiftedJet, Matrix.of_apply]
    split <;> simp
  intro φ
  obtain ⟨g,γ,hγ,hU,box⟩ := all φ
  subst g
  refine ⟨γ,hγ,?_⟩
  intro g
  intro i t x M left
  obtain ⟨h₁,h₂,hdir,bounds⟩ := data i
  obtain ⟨hdeg,hcoeff⟩ := bounds t φ
  have hm0 : M.det ≠ 0 := by
    unfold M
    rw [Matrix.det_transpose, Matrix.det_mul, hdet, mul_one]
    exact htan
  exact box tangent matrix x M⁻¹ (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm0))
    hl hr hn hm r₁ r₂ g₂ (q t) h₁ h₂ hg₂ cut ht hdeg hw hz hcoeff hη hρ hδ hu ha hcut cost hB hd hK
    hdir hm₃ hN hJ hbits hmain htube
#print axioms threeGridRawSourceReadN7
end Q484.ChartPhysical

