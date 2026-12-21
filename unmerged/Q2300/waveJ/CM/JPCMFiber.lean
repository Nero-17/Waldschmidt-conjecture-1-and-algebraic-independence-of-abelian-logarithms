import JPCMChart
import JPCMCross
import JMCMFiber
import JMCMProduct
import JLCMTorusFiber
import JLCMAlgebraic
import JLCMModel
import JLCMRoots

namespace Q484.JointCrystal

theorem cm_full_torus_fiber_from_chart (F L : Type*) [Field F] [CharZero F]
    [Field L] [CharZero L] [IsAlgClosed L] (σ : L →+* F)
    {I V G B : Type*} [Finite I] [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup B] 
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ζ : Lˣ) (hζ : IsPrimitiveRoot (ζ : L) n)
    (ι : (I → Additive Fˣ) →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k, ι k = g)
    (hn2 : 2 ≤ n)
    (c : G → I → Fˣ)
    (chart : B → (I → Fˣ) → G)
    (proj : ∀ b, b ≠ 0 → ∀ t, π (chart b t) = b)
    (shift : ∀ b, b ≠ 0 → ∀ k t, ι k + chart b t = chart b (fun i => (k i).toMul * t i))
    (read : ∀ b, b ≠ 0 → ∀ t, c (chart b t) = t)
    (H : localTorsion n B → I → Fˣ)
    {R S : Type*} [CommRing R] [CommRing S]
    (arch : R →+* S) (hinj : Function.Injective arch) (ev : R → F)
    (graph : ∀ b d : localTorsion n B, b ≠ 0 → d ≠ 0 → b + d ≠ 0 →
      ∀ i, ∃ N₁ D₁ N₂ D₂ : R,
      arch N₁ * arch D₂ = arch N₂ * arch D₁ ∧
      ev (N₁ * D₂) = ev N₁ * ev D₂ ∧ ev (N₂ * D₁) = ev N₂ * ev D₁ ∧
      ev D₁ * (H (b+d) i : F) = ev N₁ ∧
      ev D₂ * (c (chart b.val (H b) + chart d.val (H d)) i : F) = ev N₂ ∧
      ev N₁ ≠ 0 ∧ ev N₂ ≠ 0)
    (label : localTorsion n B ≃ (ZMod n × ZMod n))

    {E D C : Type*} [AddCommGroup E] [AddCommGroup D] [AddCommGroup C]
    (r : E →+ D) (surj : Function.Surjective r) [Module L r.ker]
    (i : (I → Additive Lˣ) →+ D) (q : D →+ C) (hi : Function.Injective i)
    (hq : Function.Surjective q)
    (ker : ∀ d : D, q d = 0 ↔ ∃ a, i a = d)
    (hc : Function.Surjective (fun c : C => n • c))
    (base : {c : C // n • c = 0} ≃ (ZMod n × ZMod n))
    (j : E →+ V) (embedding : Function.Injective j)
    (x : E) (y : V) (hy : n • y = j x) :
    ∃! z : E, n • z = x ∧ j z = y := by
  refine cm_full_torus_fiber_of_regular_products F L σ p onto n hn ζ hζ ι π inj
    exactness hn2 c (cm_chart_action π ι chart proj exactness shift c read)
    (fun b => chart b.val (H b)) ?_ ?_ label r surj i q hi hq ker hc base j embedding x y hy
  · intro b hb
    exact proj _ (fun e => hb (Subtype.ext e)) _
  · intro b d hb hd h k
    obtain ⟨a, u, z, v, cross, left, right, ha, hz, na, nz⟩ := graph b d hb hd h k
    have nonzero : (b + d).val ≠ 0 := fun e => h (Subtype.ext e)
    rw [read _ nonzero]
    exact cm_chart_specialization arch hinj ev _ _ a u z v cross left right ha hz na nz

end Q484.JointCrystal
