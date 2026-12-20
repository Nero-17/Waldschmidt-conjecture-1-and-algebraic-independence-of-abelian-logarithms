import Q484.JointCrystal.ManyNodeMarkedRank
import Q484.Smooth.GlobalShiftIdeal
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Arch Q484.Compression Q484.Smooth Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {G : Type} [DecidableEq G] {d N : ℕ} [NeZero N]

def manyNodeJetOrder (J : ℕ) (q : G → Fin d → ZMod N) (hq : Function.Bijective q) :=
  (globalJetOrder G d J).trans ((Equiv.ofBijective q hq).prodCongr (Equiv.refl _))

theorem manyNodeShiftLetter (J : ℕ) (q : G → Fin d → ZMod N) (hq : Function.Bijective q)
    (ψ : G → ℂ) (w : Fin d → ℂ)
    (b : (Fin d → ZMod N) → (Fin d → ℕ) → ℂ)
    (hb : ∀ y, b (q y) = stationJetCoeff ψ (fun _ => w) y) :
    shiftedJet (jetIndices d J) (manyNodeJetOrder J q hq) 1 b =
      globalShiftLetter J ψ w := by
  ext y x
  simp only [shiftedJet,Matrix.of_apply,globalShiftLetter,manyNodeJetOrder,
    Prod.map_fst,Prod.map_snd,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.ofBijective_apply,Equiv.refl_apply,
    Equiv.Perm.one_apply,hq.injective.eq_iff,hb]
  split <;> simp_all

theorem manyNodeShiftIdeal {α β K : Type} [Group G] [Fintype G] [Field K] {k : ℕ}
    (τ : K →+* ℂ) (J : ℕ) (χ : α × β → G → G →* Kˣ)
    (q : α × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (M : α × β → Matrix (Fin d) (Fin d) ℂ) (e : Fin k ≃ α × β × Fin d)
    (b : Fin k → ℤ) (r : α × β)
    (f : (Fin d → ZMod N) → (Fin d → ℕ) → ℂ)
    (hf : ∀ y, f (q r y) = stationJetCoeff
      (fun v => τ (globalShiftChar (χ r) (q r) (hq r)
        (fun i => -(b (e.symm (r.1,r.2,i)) : ZMod N)) v : K))
      (fun _ => M r *ᵥ (fun i => -(b (e.symm (r.1,r.2,i)) : ℂ))) y) :
    shiftedJet (jetIndices d J) (manyNodeJetOrder J (q r) (hq r)) 1 f =
      globalShiftIdeal τ J χ q hq M e b r :=
  manyNodeShiftLetter J (q r) (hq r) _ _ f hf

#print axioms manyNodeShiftIdeal
end
end Q484.JointCrystal


