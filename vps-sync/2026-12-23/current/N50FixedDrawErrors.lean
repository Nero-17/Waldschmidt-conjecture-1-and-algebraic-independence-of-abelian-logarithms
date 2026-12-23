import N50_Pattern
import N50_Mesh
import N50_Errors
import Q484.Spectral.LatticeApproximant
import Q484.Spectral.LatticeProfileCost

namespace Q484.Spectral
open Real Finset
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem n50_reduce_power {a D : ℝ} (h : a ≤ D) (p : ℤ) :
    ∃ p' : ℤ, (2 : ℝ)^⌈D⌉₊ * p = (2 : ℝ)^⌈a⌉₊ * p' := by
  have hle : ⌈a⌉₊ ≤ ⌈D⌉₊ := Nat.ceil_mono h
  refine ⟨(2 : ℤ)^(⌈D⌉₊ - ⌈a⌉₊) * p, ?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

theorem n50_fixed_draw_errors {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (e : Fin (R * R^(r+2)) ≃ (Fin r → Fin R) × Fin (R^3))
    (E Z G : CellArray c ℝ) (b q : ℕ) (ε l u : ℝ) (w : latticeDraw c seq) :
    let N := R^(r+2)
    let C := ∑ j, ((P j).sites.card : ℝ) * r * Real.logb 2 (P j).m
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
    let a := rate R * N
    0 < a →
    (∀ x y, ∃ p z : ℤ,
      latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        (latticeSignBits c seq w) y x =
        ((latticeKeptValue c seq e E Z G l u w x y +
          2 ^ ⌈(u*q-(1-u)*b) * ((R*N : ℕ) : ℝ)⌉₊ * (p : ℝ) +
          (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
      |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate R) * N)) →
    ∀ {S : Type} (snap : ↥(latticeLocations P) → S),
      let Y := latticeMeshExact c seq w (latticeSignBits c seq w) snap
      let V := gridReindex (latticeMeshEquiv c snap) (latticeKeptMatrix c seq e E Z G l u w)
      Y ≠ 0 ∧ V ≠ 0 ∧ (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
      (∀ {h : Fin r → ℝ} (d : PortChoice P h),
        Function.Bijective (fun z : {z // Y z ≠ 0} => (latticeMeshEquiv d snap z.val).2)) ∧
      ∀ z, ∃ p t : ℤ, Y z = V z + ((2 ^ ⌈a⌉₊ * (p : ℝ) : ℝ) : ℂ) +
        (((t : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
        |(t : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-a) := by
  intro N C rate a ha hw S snap Y V
  have hle : a ≤ (u*q-(1-u)*b) * ((R*N : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← mul_assoc]
    have hr : rate R ≤ (u*q-(1-u)*b) * R := by
      unfold rate sweepCommonRate
      exact min_le_left _ _
    exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg N)
  let D := shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w)
  let sign := latticeSignBits c seq w
  let K := latticeKeptValue c seq e E Z G l u w
  have tails : ∀ x y, ∃ p t : ℤ, latticeRawContraction D sign y x =
      ((K x y + 2 ^ ⌈a⌉₊ * (p : ℝ) + (t : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
      |(t : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-a) := by
    intro x y
    obtain ⟨p,t,hp,ht⟩ := hw x y
    obtain ⟨p',he⟩ := n50_reduce_power hle p
    rw [he] at hp
    exact ⟨p',t,hp,by rw [neg_mul] at ht; exact ht⟩
  have bij : ∀ {h : Fin r → ℝ} (d : PortChoice P h),
      Function.Bijective (fun z : {z // Y z ≠ 0} => (latticeMeshEquiv d snap z.val).2) :=
    fun {_} d => latticeMeshProjection c d seq w sign snap
  refine ⟨?_,?_,fun z => latticeDrawTernary c seq w sign
    (latticeBoundaryEquivLocations P ((incidenceEquiv snap (latticeBoundaryAlphabet P)).symm z)),
    bij,?_⟩
  · obtain ⟨z,_⟩ := (bij c).2 (fun _ _ _ _ => 0)
    exact fun h => z.property (congrFun h z.val)
  · apply (gridReindex_ne_zero _ _).mpr
    apply latticeKeptMatrix_ne_zero
    obtain ⟨x,hx⟩ := latticeApproximant_column D sign K a ha (b * (R*N)) tails (fun _ _ _ _ => 0)
    exact fun h => hx (congrFun (congrFun h x) (fun _ _ _ _ => 0))
  · intro z
    obtain ⟨p,t,hp,ht⟩ := tails (latticeMeshEquiv c snap z).1 (latticeMeshEquiv c snap z).2
    rw [Complex.ofReal_add,Complex.ofReal_add] at hp
    exact ⟨p,t,hp,ht⟩

#print axioms n50_fixed_draw_errors
end Q484.Spectral
