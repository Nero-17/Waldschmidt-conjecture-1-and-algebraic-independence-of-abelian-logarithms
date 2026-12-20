import Q484.Main.PrimeStability
import Q484.CrystalFull.ManySimultaneous

namespace Q484.MixedSlots
open Q484.Main Q484.Scales Q484.CrystalFull Q484.JointCrystal Q484.Height Filter

theorem threeGridPrimeWindowN6 {I : Type} [DecidableEq I] [Fintype I]
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {W : Option I → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (W i) L)
    (hg : ∀ᶠ p : Nat.Primes in cofinite, GoodPlace betti p)
    {b : ℕ} (hb : 0 < b) {P : ℕ → Prop} (hp : ∀ᶠ l in atTop, P l) :
    ∀ᶠ r : ℕ in atTop, ∀ j : ℕ, ∀ l : ↥(primeWindowSet (window b r j)),
      GoodPlace betti ⟨l.val,(primeWindow_mem l.property).2.2⟩ ∧ P l.val := by
  have bad : {p : Nat.Primes | ¬ GoodPlace betti p}.Finite := hg
  obtain ⟨m,hm⟩ := (bad.image (fun p : Nat.Primes => p.val)).bddAbove
  obtain ⟨n,hn⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop n] with r hr hr'
  intro j l
  have hstep : 0 < step b j := by unfold step; positivity
  have hwin : r ≤ window b r j := by
    unfold window
    exact Nat.le_self_pow (by positivity) r
  have hl := hwin.trans_lt (primeWindow_mem l.property).1
  refine ⟨?_,hn _ (hr'.trans hl.le)⟩
  by_contra h
  exact (hr.trans_lt hl).not_ge (hm (show l.val ∈
    (fun p : Nat.Primes => p.val) '' {p : Nat.Primes | ¬ GoodPlace betti p} from
      ⟨⟨l.val,(primeWindow_mem l.property).2.2⟩,h,rfl⟩))

#print axioms threeGridPrimeWindowN6
end Q484.MixedSlots
