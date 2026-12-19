import Q484.CrystalFull.FrameWindowApply22
import Q484.SingleCrystal.ChainNodeArchGridsSource
import Q484.HeightFull.MarkedArchCurveX

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.HeightFull Finset NumberField
open scoped Classical NumberField
set_option maxHeartbeats 2400000

theorem frameWindowPoleBound22 (D : ArchGridsSource) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {B : Type} [AddCommGroup B]
      (emb : B →+ D.T) (X : B → ℂ),
      (∀ b z, b ≠ 0 → D.π z = emb b → D.S z ≠ 0 → X b = D.U z / D.S z ^ 2) →
      ∀ {ε : ℝ}, 0 < ε → ∀ (b : B) (r p : ℂ), D.π (r-p) = emb b →
        H / ε^2 < ‖X b‖ → ∃ k l : ℤ,
          dist r (p + (k : ℝ) • D.P.a + (l : ℝ) • D.P.b) < ε := by
  obtain ⟨H,hH,bound⟩ := markedArchCurveX D.π D.K D.hK D.cover D.S D.U D.h D.hu D.hz
  refine ⟨H,hH,?_⟩
  intro B _ emb X eq ε he b r p rep large
  by_contra missing
  apply (not_le.mpr large)
  apply bound emb X eq he b
  intro w hw
  obtain ⟨k,hk⟩ := (D.exactness (r-p-w)).mp (by rw [map_sub,rep,hw,sub_self])
  have hk' : r-p-w = (k.1 : ℝ) • D.P.a + (k.2 : ℝ) • D.P.b := by
    rw [← hk]
    simp [D.eqP,FW.period,Complex.real_smul]
  apply le_of_not_gt
  intro h
  apply missing
  refine ⟨k.1,k.2,?_⟩
  rw [add_assoc,← hk',dist_eq_norm,show r - (p + (r-p-w)) = w by abel]
  exact h

variable {I J : Type} [Fintype I] [DecidableEq I] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I J)

include idx in
theorem frameWindowPole22 {P V F ι : Type} [Fintype P] [Field F] [NumberField F]
    [Finite ι] (D : ι → ArchGridsSource) :
    ∃ C H : ℝ, 0 < C ∧ 1 ≤ H ∧
    ∀ (x : (Fin d → ZMod N) → V → F) (A ε : ℝ), 0 < ε → H/ε^2 ≤ Real.exp A →
    ∀ q : ℕ,
    Fintype.card (CurveBoxBlock I)*(Fintype.card P*⌊(2*C*ε*N+2)^2⌋₊)*q ≤ N^2 →
    (∀ w : InfinitePlace F,
      ∃ (shift : CurveBoxBlock I → ZMod N → ℂ) (pole : CurveBoxBlock I → P → ℂ)
        (σ : CurveBoxBlock I → ι) (perm : CurveBoxBlock I → ZMod N →
          ((Fin 2 → ZMod N) ≃ (ZMod N × ZMod N))),
      ∀ y i, ∃ b p, let a := y (idx.symm .scalar)
                     let z := perm b a (curveBoxPair idx b y)
                     let r := shift b a + ((z.1.val:ℝ)/N) • (D (σ b)).P.a +
                       ((z.2.val:ℝ)/N) • (D (σ b)).P.b
                     ∃ (B : Type) (grp : AddCommGroup B), letI := grp
                     ∃ (emb : B →+ (D (σ b)).T)
                       (X : B → ℂ) (u : B),
                       (∀ v t, v ≠ 0 → (D (σ b)).π t = emb v → (D (σ b)).S t ≠ 0 →
                         X v = (D (σ b)).U t / (D (σ b)).S t ^ 2) ∧
                       (D (σ b)).π (r-pole b p) = emb u ∧ X u = w.embedding (x y i)) →
    ∃ arch : InfinitePlace F → (Fin d → ZMod N) → Prop,
      (∀ w y, (univ.filter fun a => ¬arch w (y + curveSampleEmbed idx a)).card * q ≤
        Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N)) ∧
      ∀ w y, arch w y → ∀ i, ‖w.embedding (x y i)‖ ≤ Real.exp A := by
  choose h _ run using fun σ => frameWindowPoleBound22 (D σ)
  obtain ⟨M,hM⟩ := (Set.finite_range h).bddAbove
  obtain ⟨C,hC,applyWindow⟩ := frameWindowApply22 (P:=P) (V:=V) (F:=F) (N:=N) idx
    (fun σ => (D σ).P.a) (fun σ => (D σ).P.b) (fun σ => (D σ).span)
  refine ⟨C,max 1 M,hC,le_max_left _ _,?_⟩
  intro x A ε he hA q hq charts
  refine applyWindow x A ε he.le q hq ?_
  intro w
  obtain ⟨shift,pole,σ,perm,read⟩ := charts w
  refine ⟨shift,pole,σ,perm,?_⟩
  intro y i large
  obtain ⟨b,p,B,add,emb,X,u,eq,rep,val⟩ := read y i
  letI := add
  refine ⟨b,p,run (σ b) emb X eq he u _ _ rep ?_⟩
  rw [val]
  exact lt_of_le_of_lt ((div_le_div_of_nonneg_right
    ((hM (Set.mem_range_self (σ b))).trans (le_max_right 1 M)) (sq_nonneg ε)).trans hA) large

#print axioms frameWindowPole22
end Q484.JointCrystal
