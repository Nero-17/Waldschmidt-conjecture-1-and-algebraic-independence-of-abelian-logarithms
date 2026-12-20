import Q484.Unnumbered.AppBRealJoinN6
namespace Q484.Unnumbered
open Real Filter Topology Asymptotics Q484.Spectral Q484.Perimeter
open scoped Classical

def controllerCopyN6 {n : ℕ} (u : Fin n → Bool) : ℕ → Fin n → Bool
  | 0 => fun _ => false
  | k+1 => fun i => if i.val = k then u i else controllerCopyN6 u k i

theorem controllerCopyN6_done {n : ℕ} (u : Fin n → Bool) : controllerCopyN6 u n = u := by
  have read (k : ℕ) (i : Fin n) (hi : i.val < k) : controllerCopyN6 u k i = u i := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [controllerCopyN6]
      dsimp only
      split
      · rfl
      · exact ih (by omega)
  exact funext fun i => read n i i.isLt

def controllerPadN6 {n : ℕ} (code : List Bool) : Fin n → Bool :=
  fun i => code[i.val]?.getD false

/-- The machine certificate at a single scale. The advice and resource
bounds are chosen before the read-only input. The branch equations below
are the external deterministic implementation and network specifications. -/
structure ControllerMachineN6 (n d : ℕ)
    (Z F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℝ) where
  code : List Bool
  size : code.length ≤ n
  advice : List Bool
  adviceCap : ℕ
  auxCap : ℕ
  stepCap : ℕ
  adviceFits : advice.length ≤ adviceCap
  aux : (Fin n → Bool) → ℕ
  work : (Fin n → Bool) → ℕ
  auxiliary : ∀ w, aux w ≤ auxCap
  time : ∀ w, work w + n ≤ stepCap
  plan : (Fin n → Bool) → ControllerPlan n d
  execute : ∀ w, (∀ i : Fin n, w i = code[i.val]?.getD false) →
    advice.length ≤ adviceCap → aux w ≤ auxCap → work w + n ≤ stepCap →
    Z w = ∑ s, (plan w).output (controllerCopyN6 w n) s
  terms : ∀ w, F w = ∑ v, ∑ q, (plan w).term v q

theorem ControllerMachineN6.self {n d : ℕ}
    {Z F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℝ}
    (M : ControllerMachineN6 n d Z F) :
    ∃ w : Fin n → Bool, ∃ P : ControllerPlan n d,
      Z w = ∑ s, P.output w s ∧ F w = ∑ v, ∑ q, P.term v q := by
  let w : Fin n → Bool := controllerPadN6 M.code
  refine ⟨w,M.plan w,?_,M.terms w⟩
  simpa only [controllerCopyN6_done] using
    M.execute w (fun _ => rfl) M.adviceFits (M.auxiliary w) (M.time w)

theorem appBMachineN6 {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (Z W : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : (Fin (h i ^ 2) → Bool), ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → ∃ q : RealSpectrumN6, 2 * (log (q.value C) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (F : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (second : ∀ᶠ i in l, ∀ u : (Fin (h i ^ 2) → Bool), ∀ x y, ∃ a : ℤ,
      |F i u x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(19*E i))
    (machines : ∃ᶠ i in l, Nonempty (ControllerMachineN6 (h i ^ 2) (2^(E i)) (Z i) (F i))) :
    False := by
  refine appBRealDirectN6 h E B hh r hr he k K hb hd
    (fun i => Fin (h i ^ 2) → Bool) (fun _ u => u) Z W first F second ?_
  exact machines.mono fun _ m => m.some.self

#print axioms appBMachineN6
end Q484.Unnumbered
