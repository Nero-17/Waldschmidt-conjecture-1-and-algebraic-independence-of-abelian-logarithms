import Q484.CrystalFull.FrameWindowSample22
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Finset NumberField Q484.CrystalFull Q484.HeightFull Q484.Geometry Q484.Local
open scoped Classical NumberField CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4000000
variable {I J : Type} [Fintype I] [DecidableEq I] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I J)
include idx in
theorem frameWindowTorsion22 {T V F SrcIdx K : Type} [Fintype T] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [Finite SrcIdx] (D : SrcIdx → ArchGridsSource) :
    ∃ C H : ℝ, 0 < C ∧ 1 ≤ H ∧ ∀ (x : (Fin d → ZMod N) → V → F) (A ε : ℝ), 0 < ε →
    H / ε^2 ≤ Real.exp A → ∀ q : ℕ,
    Fintype.card (CurveBoxBlock I)*(Fintype.card (Option (Bool × T))*⌊(2*C*ε*N+2)^2⌋₊)*q ≤ N^2 →
    (∀ w : InfinitePlace F,
      ∃ (σ : CurveBoxBlock I → SrcIdx) (M : CurveBoxBlock I → ManyNodeVectorModel K)
        (X : ∀ b, (M b).A.pointsOver F → F)
        (P : ∀ b, T → (M b).A.pointsOver F)
        (e : ∀ b, (D (σ b)).Embed (M b) w.embedding (X b))
        (β : ∀ b, killedBy N ((M b).A.pointsOver F) ≃+ ZMod N × ZMod N)
        (base : ∀ b, ZMod N → (M b).A.pointsOver F)
        (row : CurveBoxBlock I → ZMod N → ((Fin 2 → ZMod N) ≃ (ZMod N × ZMod N))),
        ∀ (y : Fin d → ZMod N) i, ∃ b, let a := y (idx.symm .scalar)
          let u := base b a + ((β b).symm (row b a (curveBoxPair idx b y))).val
          x y i = X b u ∨ ∃ j, x y i = X b (u + P b j) ∨ x y i = X b (u - P b j)) →
    ∃ arch : InfinitePlace F → (Fin d → ZMod N) → Prop,
      (∀ w y, (univ.filter fun a => ¬arch w (y + curveSampleEmbed idx a)).card * q ≤
        Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N)) ∧
      ∀ w y, arch w y → ∀ i, ‖w.embedding (x y i)‖ ≤ Real.exp A := by
  obtain ⟨C,H,hC,hH,run⟩ := frameWindowSample22 (N:=N) (T:=T) (V:=V) (K:=K) (F:=F) idx D
  refine ⟨C,H,hC,hH,?_⟩
  intro x A ε he cap q count cover
  refine run x A ε he cap q count ?_
  intro w
  obtain ⟨σ,M,X,P,e,β,base,row,rep⟩ := cover w
  choose p hp using fun b => markedArchPermBase (β b) (D (σ b)).π (e b).emb
    (e b).inj (D (σ b)).Λ (D (σ b)).onto (D (σ b)).hinj (D (σ b)).exactness
    (D (σ b)).P.a (D (σ b)).P.b (D (σ b)).eqP
  choose shift hs using fun b a => (D (σ b)).onto ((e b).emb (base b a))
  refine ⟨shift,σ,fun b a => (row b a).trans (p b),M,X,P,e,?_⟩
  intro y i
  obtain ⟨b,h⟩ := rep y i
  let a := y (idx.symm .scalar)
  refine ⟨b,base b a + ((β b).symm (row b a (curveBoxPair idx b y))).val,?_,h⟩
  rw [add_assoc,map_add,hs,map_add (e b).emb]
  exact congrArg ((e b).emb (base b a) + ·) (hp b (row b a (curveBoxPair idx b y)))
#print axioms frameWindowTorsion22
end Q484.JointCrystal

