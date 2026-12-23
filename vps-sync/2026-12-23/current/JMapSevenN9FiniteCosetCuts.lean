import JMapSevenN9CosetHyperplaneDimension
import JMapSevenN9ZeroDimensionalCosets

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart TopologicalSpace Topology
open scoped CategoryTheory.MonObj Classical ENat
namespace Q484.Local
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem n9DimPred {d : WithBot ℕ∞} {u : ℕ} (h : d < ((u+1 : ℕ) : WithBot ℕ∞)) :
    d ≤ (u : WithBot ℕ∞) := by
  by_cases hd : d = ⊥
  · exact hd.le.trans bot_le
  obtain ⟨m,rfl⟩ := WithBot.ne_bot_iff_exists.mp hd
  have hm : m < ((u+1 : ℕ) : ℕ∞) := WithBot.coe_lt_coe.mp h
  change (↑m : WithBot ℕ∞) ≤ ↑(u : ℕ∞)
  apply WithBot.coe_le_coe.mpr
  change m ≤ (u : ℕ∞)
  cases m using ENat.recTopCoe with
  | top => exact (not_top_lt hm).elim
  | coe n => exact ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hm))

section
variable {X H U : Type} [TopologicalSpace X] (cut : H → Set X) (good : H → Prop)
    (ev : U → X) (hit : U → Prop)

def N9CutChain : List H → Set X → Set X → Prop
  | [], W, Z => W = Z
  | f :: fs, W, Z =>
    let V := W ∩ cut f
    good f ∧ IsClosed W ∧ 0 < topologicalKrullDim W ∧ IsClosed V ∧
      topologicalKrullDim V < topologicalKrullDim W ∧
      (∀ x, hit x → (ev x ∈ V ↔ ev x ∈ W)) ∧ N9CutChain fs V Z

private theorem n9IterateCuts
    (step : ∀ W : Set X, IsClosed W → 0 < topologicalKrullDim W →
      ∃ f, good f ∧ IsClosed (W ∩ cut f) ∧
        topologicalKrullDim (W ∩ cut f : Set X) < topologicalKrullDim W ∧
        ∀ x, hit x → (ev x ∈ W ∩ cut f ↔ ev x ∈ W))
    (u : ℕ) (W : Set X) (hw : IsClosed W) (hd : topologicalKrullDim W ≤ u) :
    ∃ (fs : List H) (Z : Set X), fs.length ≤ u ∧ N9CutChain cut good ev hit fs W Z ∧
      IsClosed Z ∧ topologicalKrullDim Z ≤ 0 ∧
      ∀ x, hit x → (ev x ∈ Z ↔ ev x ∈ W) := by
  induction u generalizing W with
  | zero =>
    exact ⟨[],W,le_rfl,rfl,hw,by simpa using hd,fun _ _ => Iff.rfl⟩
  | succ u ih =>
    by_cases pos : 0 < topologicalKrullDim W
    · obtain ⟨f,hf,hc,drop,keep⟩ := step W hw pos
      obtain ⟨fs,Z,len,chain,hz,dz,final⟩ :=
        ih (W ∩ cut f) hc (n9DimPred (drop.trans_le hd))
      exact ⟨f :: fs,Z,Nat.succ_le_succ len,⟨hf,hw,pos,hc,drop,keep,chain⟩,
        hz,dz,fun x hx => (final x hx).trans (keep x hx)⟩
    · exact ⟨[],W,Nat.zero_le _,rfl,hw,le_of_not_gt pos,fun _ _ => Iff.rfl⟩
end

variable {L I : Type} [Field L] [Finite I]
variable {K : Type} [Field K] [NumberField K] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem n9FiniteCosetCuts (N : ℕ) (hN : 0 < N)
    (milne : IsFinite ((n9FWActualAbelian A s k).multiplication N).left)
    (b : Fin k → (Over.mk s ⟶ A.variety))
    (W : Set (fwBase A s k)) (hw : IsClosed W) (u : ℕ) (hd : topologicalKrullDim W ≤ u)
    (e : (n9FWActualAbelian A s k).variety.left ⟶ space I L) [IsClosedImmersion e]
    (he : e ≫ projection I L = (n9FWActualAbelian A s k).variety.hom) :
    let B := n9FWActualAbelian A s k
    let F := (B.multiplication N).left ≫ e
    let y := (fwPointEquiv A s k (Pi.lift b)).left ≫ F
    let good := fun f : grading I L 1 => f.val ≠ 0 ∧
      y (⊥ : PrimeSpectrum L) ∉ Proj.basicOpen (grading I L) f.val
    let cut := fun f : grading I L 1 =>
      F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
    let hit := fun x : Fin k → (Over.mk s ⟶ A.variety) => ∀ i, (x i)^N = (b i)^N
    ∃ (fs : List (grading I L 1)) (Z : Set (fwBase A s k))
      (S T : Finset (Fin k → (Over.mk s ⟶ A.variety))),
      fs.length ≤ u ∧ N9CutChain cut good (fwEval A s k) hit fs W Z ∧
      IsClosed Z ∧ topologicalKrullDim Z ≤ 0 ∧
      (∀ x, hit x → (fwEval A s k x ∈ Z ↔ fwEval A s k x ∈ W)) ∧
      (∀ x, x ∈ S ↔ fwEval A s k x ∈ Z) ∧ T = S.filter hit ∧
      (∀ x, x ∈ T ↔ fwEval A s k x ∈ W ∧ hit x) ∧ T.card ≤ S.card := by
  intro B F y good cut hit
  have step (V : Set (fwBase A s k)) (hv : IsClosed V) (pos : 0 < topologicalKrullDim V) :
      ∃ f, good f ∧ IsClosed (V ∩ cut f) ∧
        topologicalKrullDim (V ∩ cut f : Set (fwBase A s k)) < topologicalKrullDim V ∧
        ∀ x, hit x → (fwEval A s k x ∈ V ∩ cut f ↔ fwEval A s k x ∈ V) := by
    obtain ⟨f,ne,miss,hc,drop,keep⟩ :=
      n9CosetHyperplaneDimension A s k N hN milne b V hv pos e he
    exact ⟨f,⟨ne,miss⟩,hc,drop,keep⟩
  obtain ⟨fs,Z,len,chain,hz,dz,keep⟩ :=
    n9IterateCuts cut good (fwEval A s k) hit step u W hw hd
  obtain ⟨S,hs,all⟩ := n9_zero_dimensional_cosets A s k Z hz dz
  obtain ⟨T,ht,bound⟩ := all N hN b
  refine ⟨fs,Z,S,T,len,chain,hz,dz,keep,hs,?_,?_,bound⟩
  · apply Finset.ext
    intro x
    rw [Finset.mem_filter,hs]
    exact ht x
  · intro x
    exact (ht x).trans ⟨fun h => ⟨(keep x h.2).mp h.1,h.2⟩,
      fun h => ⟨(keep x h.2).mpr h.1,h.2⟩⟩

#print axioms n9FiniteCosetCuts
end Q484.Local
