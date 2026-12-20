import Q484.HeightFull.OrbitPureZero
import Q484.MixedFull.PhysicalJetCorrections
namespace Q484.Height
open Q484.Crystal Q484.Mixed Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 4000000
variable {I B₀ : Type} [LinearOrder I] [AddCommGroup B₀] {N d : ℕ} [NeZero N]
    (β : killedBy N B₀ ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
def purePair (side : Bool) (j : Fin 2) (x : Rows) : ZMod N × ZMod N :=
  let t : Fin 2 → Col I (PairIndex I) := if side then fun i => .moving i j else fun i => .fixed i j
  (x (idx.symm (t 0)),x (idx.symm (t 1)))

def pureSet (side : Bool) : Finset Rows :=
  Finset.univ.filter fun x : Rows => Multiplicative.ofAdd x ∈ orbitPureBad β idx side

theorem pureSample (side : Bool) (s : Finset Rows)
    (hi : ∀ j, Set.InjOn (purePair (N := N) idx side j) ↑s) {c : ℕ} (bad : Finset Rows)
    (x : Rows) (h : (s.filter fun y => x+y ∈ bad).card ≤ c) :
    (s.filter fun y => x+y ∈ bad ∪ pureSet β idx side).card ≤ c+2 := by
  let z := fun j => s.filter fun y => Multiplicative.ofAdd (x+y) ∈ orbitPureZero β idx side j
  have one (j : Fin 2) : (z j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have hz (y) (hy : y ∈ z j) : purePair (N := N) idx side j x + purePair (N := N) idx side j y = 0 := by
      have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
      have hh : β.symm (purePair (N := N) idx side j x + purePair (N := N) idx side j y) = 0 := by
        apply Subtype.ext
        cases side <;> exact he
      exact β.symm.injective (hh.trans (map_zero β.symm).symm)
    intro y hy w hw
    exact hi j (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hw).1
      (add_left_cancel ((hz y hy).trans (hz w hw).symm))
  have sub : (s.filter fun y => x+y ∈ bad ∪ pureSet β idx side) ⊆
      (s.filter fun y => x+y ∈ bad) ∪ (z 0 ∪ z 1) := by
    intro y hy
    simp only [pureSet,orbitPureBad,z,Finset.mem_filter,Finset.mem_union,Finset.mem_univ] at hy ⊢
    tauto
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add h ((Finset.card_union_le _ _).trans (Nat.add_le_add (one 0) (one 1)))))
theorem pureSampleLift (side : Bool) (s : Finset Rows) (hs : s.card ≤ N^2) :
    ∃ f : ↥s ↪ Rows, (∀ j, Set.InjOn (purePair (N := N) idx side j) ↑(Finset.univ.map f)) ∧
      ∀ x : ↥s, ∀ i : Fin d,
        (∀ a b, idx i ≠ (if side then .moving a b else .fixed a b)) → f x i = x.val i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (ZMod N × ZMod N) by
      simpa [Fintype.card_prod,ZMod.card,pow_two] using hs)
  let g : ↥s → Rows := fun x i =>
    match idx i with
    | .moving a _ => if side then (if a = 0 then (e x).1 else (e x).2) else x.val i
    | .fixed a _ => if side then x.val i else (if a = 0 then (e x).1 else (e x).2)
    | _ => x.val i
  have hg (j : Fin 2) (x : ↥s) : purePair idx side j (g x) = e x := by
    cases side <;> simp [purePair,g]
  have inj : Function.Injective g := by
    intro x y h
    exact e.injective ((hg 0 x).symm.trans ((congrArg (purePair idx side 0) h).trans (hg 0 y)))
  refine ⟨⟨g,inj⟩,?_,?_⟩
  · intro j x hx y hy h
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    exact congrArg g (e.injective ((hg j a).symm.trans (h.trans (hg j b))))
  · intro x i h
    change g x i = _
    unfold g
    cases he : idx i <;> cases side <;> simp [he] at h ⊢

theorem orbitPureCorrection {F S : Type} [Fintype S] [Field F] [NumberField F]
    {J : ℕ}
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (sample : Finset Rows) (hs : sample.Nonempty) (p B c : ℕ) (hp : p^2 ≤ sample.card)
    (R : ℝ) (hr : 0 ≤ R) (hp' : R^31 ≤ (p:ℝ))
    (bad : FinitePlace F → Finset Rows) (bad' : InfinitePlace F → Finset Rows)
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (side : Bool) (hi : ∀ j, Set.InjOn (purePair (N := N) idx side j) ↑sample) (H : ℝ) (hh : 0 ≤ H) (hb : ballThreshold F + sample.card * H ≤ B * Real.log 2)
    (a : S → Rows → (Fin d → ℕ) → F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ a u i k = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → i ∉ pureSet β idx side → ∀ k, (∑ j, k j) ≤ J →
      l (a u i k) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → i ∉ pureSet β idx side → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (a u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + ((c+2:ℕ):ℝ) * (((sample.card : ℝ)+1)^(c+2) * (((sample.card : ℝ)+1)^(c+2) + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let raw := fun u => productJet J (a u)
    let T := sample.card
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ (c+2)) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (JetIndex d J × Rows) (JetIndex d J × Rows) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × Rows) : ℝ) * (2 * ((c+2:ℕ):ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤
        max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^(c+2))) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤
        (2:ℝ)^aMax + ((c+2:ℕ):ℝ) * (((T:ℝ)+1)^(c+2) * ((2:ℝ)^aMax * ((T:ℝ)+1)^(c+2) + 1))) := by
  refine commonPhysicalJet (J := J) q place recvHeight fw sample hs p B (c+2) hp R hr hp'
    (fun l => bad l ∪ pureSet β idx side) (fun l => bad' l ∪ pureSet β idx side)
    (fun l x => pureSample β idx side sample hi _ x (hf l x))
    (fun l x => pureSample β idx side sample hi _ x (ha l x)) H hh hb a hrow b aa ?_ ?_
    A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  · intro l u i h
    exact reg l u i (fun e => h (Finset.mem_union_left _ e)) (fun e => h (Finset.mem_union_right _ e))
  · intro l u i h
    exact reg' l u i (fun e => h (Finset.mem_union_left _ e)) (fun e => h (Finset.mem_union_right _ e))
end
#print axioms pureSampleLift
#print axioms orbitPureCorrection
end Q484.Height



