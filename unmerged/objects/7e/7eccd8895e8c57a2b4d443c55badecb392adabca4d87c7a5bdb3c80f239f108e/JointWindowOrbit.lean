import Q484.CrystalFull.JointWindowInterpolation
import Q484.JointCrystal.CurveWord

namespace Q484.CrystalFull
open Q484.Scales Q484.JointCrystal Q484.Crystal Q484.General Q484.Stopping Filter
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem joint_orbit_grid {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    [Fintype (MarkIndex ι κ ⊕ Fin 5)] {k l b d h : ℕ}
    {j q : ℕ → ℕ} {S : ℕ → Finset ℕ}
    [Finite ι] [Finite κ] (i i' : κ → ι) (τ : ℤ)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col ι κ → ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t)
    {e : FrameWord ι κ h} {G : Set (FrameWord ι κ h → ℤ)}
    (hb : 0 < b) (hk : 0 < k)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e (tensorPower h x) G k l b d r (j r) (q r) (S r))
    (a : MarkIndex ι κ ⊕ Fin 5 → ℕ) (u v z : ℕ) (α c : ℝ)
    (s : Finset (Fin 5 → ℤ)) :

    ∃ R T : ℕ, ∀ᶠ r in atTop,
      let F := stageSystem (tensorPower h x) G d (level b d) (cutoff b) r (j r)
      let m := Q484.Main.sampledIndex F (S r) (q r)
      (∀ t n w : ℕ, t ≤ m^u →
        (n : ℝ) ≤ precision α m (degree b r (j r)) * smoothR m ^ c →
        w ≤ m^v → t*((n+1)*w) < m^(u+(3+1+v)+1)) ∧
      (∃ y : Node ι κ (m^(u+(3+1+v)+1)), ∀ t, (y t).val = a t) ∧
      Fintype.card (Node ι κ (m^(u+(3+1+v)+1))) * m^z ≤ 2^(auxU k m / 2) ∧
      ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
      R*prevBits b r (j r)+T < P.card → curveTests i i' τ h F P →
      Nonempty (Orbit (FrameTensor ι κ h) s U (equationSpace ℂ F)
        (fun _ : Node ι κ (m^(u+(3+1+v)+1)) => Real.exp (-(6*(m:ℝ)+3+((m^4:ℕ):ℝ))))) := by

  obtain ⟨R,T,orb⟩ := stoppedOrbit ι κ h s
  obtain ⟨t,mark⟩ := marksStable_of_primes i i' τ h
  refine ⟨R+(Fintype.card (FrameWord ι κ h) + 1),T+t,?_⟩
  have scale := conditioned_scales
    (F := fun r => stageSystem (tensorPower h x) G d (level b d) (cutoff b) r (j r))
    (P := S) (q := q) (k := k) (p := l) (e := e) (x := tensorPower h x)
    hb (sel.mono fun _ t => t.stage) (sel.mono fun _ t => t.sampling)
  have hv : V.det ≠ 0 := by rwa [← he]
  have hsc : x .scalar ≠ 0 := by rw [hx .scalar trivial]; exact hu
  filter_upwards [sel,joint_interpolation hb hk sel a u v z α c,
    scale.m_top.eventually (eventually_ge_atTop 4096),
    scale.m_top.eventually (sectionCost_cubic (Fintype.card (FrameWord ι κ h)) 1),
    scale.m_top.eventually (gridResetCost h (u+(3+1+v)+1) i i' τ U V x hu hsc)]
    with r sr grid hm sec cost
  let F := stageSystem (tensorPower h x) G d (level b d) (cutoff b) r (j r)
  let m := Q484.Main.sampledIndex F (S r) (q r)
  obtain ⟨bits,y,hy,near⟩ := grid.2.2.2
  refine ⟨grid.1,grid.2.1,grid.2.2.1,?_⟩
  intro P hp many tests
  rw [add_mul] at many
  have stable := mark F (prevBits b r (j r)) P hp sr.rows (by
    rw [mul_comm (prevBits b r (j r))]
    change t + (Fintype.card (FrameWord ι κ h) + 1) * prevBits b r (j r) < P.card
    omega) (fun p h _ => (tests p h).1)
  have cg := cost (m^(u+(3+1+v)+1)) le_rfl
  exact orb (N := m^(u+(3+1+v)+1)) i i' τ U V x y F P (prevBits b r (j r)) m he hv hx hy sr.rows hp (fun p h _ a _ => (tests p h).2 a) (by omega) stable hm
    (sec _ (by simpa only [one_mul] using bits)) cg.1 cg.2.1 cg.2.2 near

end Q484.CrystalFull




