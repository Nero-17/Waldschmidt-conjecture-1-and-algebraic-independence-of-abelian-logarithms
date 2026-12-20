import Q484.HeightFull.H23DenseFrame
import Q484.HeightFull.H23CubeSlope

namespace Q484.Height
open Filter Q484.HeightFull Q484.HeightFull.MarkedArchSigmaData
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem h23FrameFromSlope {L T A : Type} [Field L] [Algebra L ℂ]
    [AddCommGroup T] [AddCommGroup A] [Infinite A]
    (i : Additive Lˣ →+ T) (p : T →+ A) (inj : Function.Injective i)
    (ker : ∀ y, p y = 0 ↔ ∃ m, i m = y) (onto : Function.Surjective p)
    {g₂ : L} {X Y : A → L} {S : ℂ → ℂ} {log : A → ℂ}
    (d : MarkedArchSigmaData (algebraMap L ℂ) g₂ X Y S log)
    (q : A) (hq : q ≠ 0) (c : ℂ)
    (s : A → T) (bad : Set A) (fin : bad.Finite)
    (sec : ∀ a ∉ bad, p (s a) = a)
    (slope : ∀ a b, a ∉ bad → b ∉ bad → a+b ∉ bad →
      a ≠ 0 → b ≠ 0 → a+b ≠ 0 → b+q ≠ 0 → a+q ≠ 0 → a+b+q ≠ 0 →
      ∃ m, i m = s a + s b - s (a+b) ∧
        (m.toMul : L) = (-algebraicSlope g₂ X Y a b - algebraicSlope g₂ X Y (a+b) q)⁻¹) :
    ∃ frame : T → ℂ, frame 0 = 1 ∧
      (∀ m y, frame (i m + y) = algebraMap L ℂ (m.toMul : L) * frame y) ∧
      (∀ a ∉ bad, a ≠ 0 → a+q ≠ 0 → frame (s a) = 1) ∧
      ∀ y z, frame (y+z) = frame y * frame z *
        cubeValue (sigmaLead (thetaRigid c S)) (log (p y)) (log (p z)) (log q) := by
  obtain ⟨D,hD⟩ := markedArchSigmaExists d
  choose r hr using onto
  let u (a : A) := if a ∈ bad then r a else s a
  have same (a : A) (ha : a ∉ bad) : u a = s a := if_neg ha
  have hu (a : A) : p (u a) = a := by
    by_cases ha : a ∈ bad
    · simp only [u, if_pos ha, hr]
    · rw [same a ha, sec a ha]
  let V : Set A := {a | a ∉ bad ∧ a ≠ 0 ∧ a+q ≠ 0}
  have nz : ∀ᶠ a : A in cofinite, a ≠ 0 := by
    change {a : A | a ≠ 0}ᶜ.Finite
    simpa using (Set.finite_singleton (0 : A))
  have ok : ∀ᶠ a in cofinite, a ∉ bad := by
    change badᶜ ∈ (cofinite : Filter A)
    exact fin.compl_mem_cofinite
  have shift (a : A) : Tendsto (fun b : A => a+b) cofinite cofinite :=
    (show Function.Injective (fun b : A => a+b) from fun _ _ h => add_left_cancel h).tendsto_cofinite
  have dense : ∀ᶠ a in cofinite, a ∈ V := by
    filter_upwards [ok,nz,(shift q).eventually nz] with a ha hn hq'
    exact ⟨ha,hn,by rwa [add_comm]⟩
  have good : ∀ a ∈ V, ∀ᶠ b in cofinite, i (D.μ a b q) = u a + u b - u (a+b) := by
    rintro a ⟨ha,hn,hq'⟩
    filter_upwards [dense,(shift a).eventually dense] with b hb hab
    obtain ⟨m,hm,he⟩ := (h23CubeSlope i s d a b q hn hb.2.1 hq hab.2.1 hb.2.2 hq' hab.2.2).mpr
      (slope a b ha hb.1 hab.1 hn hb.2.1 hab.2.1 hb.2.2 hq' hab.2.2)
    have eq : D.μ a b q = m :=
      Additive.toMul.injective (Units.ext ((algebraMap L ℂ).injective ((hD a b q).trans he.symm)))
    rw [eq,hm,same a ha,same b hb.1,same (a+b) hab.1]
  obtain ⟨t,_,ht,_,_,frame,h0,tr,norm,prod⟩ :=
    h23DenseFrame i p inj ker u hu (fun a b => D.μ a b q) (D.zero 0 q)
      (fun a b z => D.assoc a b z q) V dense good
  refine ⟨frame,h0,tr,?_,?_⟩
  · intro a ha hn hq'
    rw [← same a ha, ← ht a ⟨ha,hn,hq'⟩, norm]
  · intro y z
    rw [prod, cubeValue_sigma d.periods]
    exact congrArg (fun v => frame y * frame z * v) (hD (p y) (p z) q)
#print axioms h23FrameFromSlope
end Q484.Height
