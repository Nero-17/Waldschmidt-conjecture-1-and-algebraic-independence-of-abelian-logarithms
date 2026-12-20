import Q484.Spectral.UnitTerminalFlux
import Q484.Tensor.ProbeTargetData
namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
noncomputable section

def sjEmptyFiberN7 {I S : Type} (g : I → S) (D : I → Type) (s : S)
    (hs : s ∉ Set.range g) : Unique (incidenceBasis g D s) where
  default := fun i => (hs ⟨i.val,i.property⟩).elim
  uniq := by intro x; funext i; exact (hs ⟨i.val,i.property⟩).elim

def sjZeroCostN7 (raw : ProbeGlobalCost) : ProbeGlobalCost :=
  fun S _ x D _ V => if V = 0 then 0 else raw S x D V

structure SJPlaneN7 (raw : ProbeGlobalCost) : Prop where
  collapse : ∀ (S : Type) [Fintype S] (y : ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    V ≠ 0 → raw S (fun _ => y) D V = 0
  move : ∀ (S : Type) [Fintype S] (x y : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
    raw S y D V ≤ raw S x D V +
      ∑ i, cartesianLength (x i) (y i) * (log (Fintype.card (D i)) / log 2)
  placed : ∀ (R : Type) [Fintype R] [Nontrivial R] (y : R → ℝ × ℝ),
    Function.Injective y → ∃ (H : OrdinarySystem R) (t : ℝ), 0 ≤ t ∧
      ∀ (I : Type) [Fintype I] (g : I → R) (D : I → Type)
        [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        raw I (y ∘ g) D V = t * (log (H.placed g D V) / log 2)
  wire : ∀ y z : ℝ × ℝ, y ≠ z →
    raw Bool (fun b => if b then z else y) (fun _ => ZMod 2)
      (fun u => wireEnd (u false) (u true)) = cartesianLength y z

theorem sjPlaneOrdN7 {raw : ProbeGlobalCost} (h : SJPlaneN7 raw) :
    (probeEuclideanTarget (sjZeroCostN7 raw)).ordinary := by
  apply ProbeTargetData.ordinary
  refine ⟨fun _ _ => Real.sqrt_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change cartesianLength x x = 0
    simp [cartesianLength]
  · intro S _ x D _
    simp [probeEuclideanTarget,sjZeroCostN7]
  · intro S _ y D _ V hv
    simpa only [probeEuclideanTarget,sjZeroCostN7,if_neg hv] using h.collapse S y D V hv
  · intro S _ x y D _ V hv
    simpa only [probeEuclideanTarget,sjZeroCostN7,if_neg hv] using h.move S x y D V hv
  · intro R _ _ y hy
    obtain ⟨H,t,ht,hp⟩ := h.placed R y hy
    refine ⟨H,t,ht,?_⟩
    intro I _ g D _ V hv
    simpa only [probeEuclideanTarget,sjZeroCostN7,if_neg hv] using hp I g D V hv
  · intro y z hy
    have hn : (fun u : Bool → ZMod 2 => wireEnd (u false) (u true)) ≠ 0 := by
      intro e
      have he := congrFun e (fun _ => 0)
      simp [wireEnd] at he
    simpa only [probeEuclideanTarget,sjZeroCostN7,if_neg hn] using h.wire y z hy
  · have inj : Function.Injective (fun i : Bool => if i then ((1,0) : ℝ × ℝ) else (0,0)) := by
      intro a b
      cases a <;> cases b <;> simp
    obtain ⟨H,_,_⟩ := h.placed Bool _ inj
    exact ⟨H⟩

#print axioms sjPlaneOrdN7
end
end Q484.Spectral

