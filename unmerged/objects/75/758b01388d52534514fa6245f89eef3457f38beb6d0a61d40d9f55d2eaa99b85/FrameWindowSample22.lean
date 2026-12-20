import Q484.CrystalFull.FrameWindowApply22
import Q484.CrystalFull.FrameWindowShift22
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Finset NumberField Q484.CrystalFull Q484.HeightFull Q484.Geometry Q484.Local
open scoped Classical NumberField CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4000000
variable {I J : Type} [Fintype I] [DecidableEq I] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I J)
include idx in
theorem frameWindowSample22 {T V F SrcIdx K : Type} [Fintype T] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [Finite SrcIdx] (D : SrcIdx → ArchGridsSource) :
    ∃ C H : ℝ, 0 < C ∧ 1 ≤ H ∧ ∀ (x : (Fin d → ZMod N) → V → F) (A ε : ℝ), 0 < ε →
    H / ε^2 ≤ Real.exp A → ∀ q : ℕ,
    Fintype.card (CurveBoxBlock I)*(Fintype.card (Option (Bool × T))*⌊(2*C*ε*N+2)^2⌋₊)*q ≤ N^2 →
    (∀ w : InfinitePlace F,
      ∃ (shift : CurveBoxBlock I → ZMod N → ℂ) (σ : CurveBoxBlock I → SrcIdx)
        (perm : CurveBoxBlock I → ZMod N → ((Fin 2 → ZMod N) ≃ (ZMod N × ZMod N)))
        (M : CurveBoxBlock I → ManyNodeVectorModel K)
        (X : ∀ b, (M b).A.pointsOver F → F)
        (P : ∀ b, T → (M b).A.pointsOver F)
      (e : ∀ b, (D (σ b)).Embed (M b) w.embedding (X b)),
        ∀ (y : Fin d → ZMod N) i, ∃ b, ∃ u : (M b).A.pointsOver F, let a := y (idx.symm .scalar)
          let z := perm b a (curveBoxPair idx b y)
          (D (σ b)).π (shift b a + ((z.1.val:ℝ)/N) • (D (σ b)).P.a +
            ((z.2.val:ℝ)/N) • (D (σ b)).P.b) = (e b).emb u ∧
          (x y i = X b u ∨ ∃ j, x y i = X b (u + P b j) ∨ x y i = X b (u - P b j))
      ) →
    ∃ arch : InfinitePlace F → (Fin d → ZMod N) → Prop,
      (∀ w y, (univ.filter fun a => ¬arch w (y + curveSampleEmbed idx a)).card * q ≤
        Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N)) ∧
      ∀ w y, arch w y → ∀ i, ‖w.embedding (x y i)‖ ≤ Real.exp A := by
  choose h hh run using fun s => frameWindowShift22 (D s)
  obtain ⟨L,hL⟩ := (Set.finite_range h).bddAbove
  obtain ⟨C,hC,applyGrid⟩ := frameWindowApply22 (N:=N) (P:=Option (Bool × T)) (V:=V) (F:=F)
    idx (fun s => (D s).P.a) (fun s => (D s).P.b) (fun s => (D s).span)
  refine ⟨C,max 1 L,hC,le_max_left _ _,?_⟩
  intro x A ε he cap q count cover
  refine applyGrid x A ε he.le q count ?_
  intro w
  obtain ⟨shift,σ,perm,M,X,P,e,rep⟩ := cover w
  choose pole _ _ hit using fun b => run (σ b) (M b) (e b) (P b)
  refine ⟨shift,pole,σ,perm,?_⟩
  intro y i hi
  obtain ⟨b,u,hu,eq⟩ := rep y i
  have big := lt_of_le_of_lt ((div_le_div_of_nonneg_right
    ((hL (Set.mem_range_self (σ b))).trans (le_max_right 1 L)) (sq_nonneg ε)).trans cap) hi
  refine ⟨b,hit b ε he _ u hu ?_⟩
  rcases eq with eq | ⟨j,eq | eq⟩
  · exact .inl (eq ▸ big)
  · exact .inr ⟨j,.inl (eq ▸ big)⟩
  · exact .inr ⟨j,.inr (eq ▸ big)⟩
#print axioms frameWindowSample22
end Q484.JointCrystal

