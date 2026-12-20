import Q484.HeightFull.SameCurveAugment
import Q484.JointCrystal.ManyNodeSampleDiagonal

namespace Q484.HeightGrid
open Q484.Height Finset
open scoped Classical
noncomputable section
variable {I J : Type} {d N p : ℕ} [NeZero N] (e : Fin d ≃ SingleCol I J)
    (f : Fin (p^2) ↪ ZMod N × ZMod N)

def rank61SingleSamplePair (b : I ⊕ Fin 2) (x : Fin d → ZMod N) : ZMod N × ZMod N :=
  match b with
  | .inl i => (x (e.symm (.inr (.inl (.inl (i,0))))), x (e.symm (.inr (.inl (.inl (i,1))))))
  | .inr j => (x (e.symm (.inr (.inr (0,j)))), x (e.symm (.inr (.inr (1,j)))))

def rank61SingleShift (v : ZMod N × ZMod N) (i : Fin d) : ZMod N :=
  match e i with
  | .inr (.inl (.inl (_,a))) => if a = 0 then v.1 else v.2
  | .inr (.inr (a,_)) => if a = 0 then v.1 else v.2
  | _ => 0

@[simp] theorem rank61SingleShift_pair (v : ZMod N × ZMod N) (b : I ⊕ Fin 2) :
    rank61SingleSamplePair e b (rank61SingleShift e v) = v := by
  cases b <;> simp [rank61SingleSamplePair, rank61SingleShift]

def rank61SingleSample : Fin (p^2) ↪ (Fin d → ZMod N) where
  toFun t := rank61SingleShift e (f t)
  inj' := by
    intro t u h
    apply f.injective
    simpa using congrArg (rank61SingleSamplePair e (.inr 0)) h

@[simp] theorem rank61SingleSample_scalar (t : Fin (p^2)) :
    rank61SingleSample e f t (e.symm (.inl ())) = 0 := by
  change rank61SingleShift e (f t) _ = _
  simp [rank61SingleShift]

@[simp] theorem rank61SingleSample_center (t : Fin (p^2)) (j : J) :
    rank61SingleSample e f t (e.symm (.inr (.inl (.inr j)))) = 0 := by
  change rank61SingleShift e (f t) _ = _
  simp [rank61SingleShift]

theorem rank61SingleSample_pair (x : Fin d → ZMod N) (t : Fin (p^2)) (b : I ⊕ Fin 2) :
    rank61SingleSamplePair e b (x + rank61SingleSample e f t) = rank61SingleSamplePair e b x + f t := by
  have h : rank61SingleSamplePair e b (x + rank61SingleSample e f t) =
      rank61SingleSamplePair e b x + rank61SingleSamplePair e b (rank61SingleShift e (f t)) := by
    cases b <;> rfl
  exact h.trans (congrArg (rank61SingleSamplePair e b x + ·) (rank61SingleShift_pair e (f t) b))

variable [Fintype I] (bad : I ⊕ Fin 2 → ZMod N → Finset (ZMod N × ZMod N))

def rank61SingleKeep (x : Fin d → ZMod N) : Prop :=
  ∀ b, rank61SingleSamplePair e b x ∉ bad b (x (e.symm (.inl ())))

theorem rank61SingleSample_bad {c : ℕ} (hc : ∀ r, ∑ b, (bad b r).card ≤ c)
    (x : Fin d → ZMod N) :
    (univ.filter fun t => ¬rank61SingleKeep e bad (x + rank61SingleSample e f t)).card ≤ c := by
  let r := x (e.symm (.inl ()))
  let cut := fun b => univ.filter fun t => rank61SingleSamplePair e b x + f t ∈ bad b r
  refine le_trans (card_le_card (t:=univ.biUnion cut) ?_) (card_biUnion_le.trans ?_)
  · intro t ht
    by_contra hn
    apply (mem_filter.mp ht).2
    intro b hm
    rw [rank61SingleSample_pair, Pi.add_apply, rank61SingleSample_scalar, add_zero] at hm
    exact hn (mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _,hm⟩⟩)
  · refine le_trans ?_ (hc r)
    apply sum_le_sum
    intro b _
    exact card_le_card_of_injOn (fun t => rank61SingleSamplePair e b x + f t)
      (fun _ ht => (mem_filter.mp ht).2) (fun _ _ _ _ he => f.injective (add_left_cancel he))

theorem rank61SingleSample_value {c : ℕ} (hc : ∀ r, ∑ b, (bad b r).card ≤ c)
    (x : Fin d → ZMod N) (good : (Fin d → ZMod N) → Prop)
    (h : ∀ y, rank61SingleKeep e bad y → good y) :
    (univ.filter fun t => ¬good (x + rank61SingleSample e f t)).card ≤ c := by
  refine le_trans (card_le_card ?_) (rank61SingleSample_bad e f bad hc x)
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,fun hk => (mem_filter.mp ht).2 (h _ hk)⟩

#print axioms rank61SingleSample_value
end
end Q484.HeightGrid
