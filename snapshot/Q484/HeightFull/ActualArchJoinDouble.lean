import Q484.HeightFull.ActualArchJoin
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Q484.JointCrystal
open NumberField Q484.Local Q484.AddChange WeierstrassCurve.Affine Real
open scoped Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
local notation "NoLabels" => (fun _ : Fin 2 => Empty)

theorem actualArchJoinDouble {K I : Type} [Field K] [NumberField K]
    [LinearOrder I] [Fintype I] {J : I → Type} [∀ i, Fintype (Labels J i)]
    (g₂ g₃ : K) (u t : ∀ i, Labels J i → K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      {N : ℕ} [NeZero N] (w : InfinitePlace F) (r : ZMod N)
      {A Z : Type} [AddCommGroup A] [AddCommGroup Z]
      (φ : A →+ Point ((markedShort g₂ g₃).baseChange F)) (_ : Function.Injective φ)
      (base : Z → I → A) (mark : ∀ i, J i → A)
      (z : Z) (a b : Fin 2 → A) (B : I ⊕ (Bool × Fin 2) → F)
      (c : ∀ i, Labels J i → F) (R H : ℝ),
      let ok := manyNodeDoubleGood base mark r z a b
      let Q := combined (base z) (fun _ => b)
      let P := marks mark
      let U := gridPhysical (J:=Labels J) (L:=F) (markedShort g₂ g₃) r.val N
        (fun i => φ (Q i)) (fun i j => φ (P i j)) (manyNodeMarkedVector B) c
      let V := gridPhysical (J:=NoLabels) (L:=F) (markedShort g₂ g₃) r.val N
        (fun i => φ (a i)) (fun _ j => Empty.elim j)
        (fun i => B (.inr (false,i))) (fun _ j => Empty.elim j)
      0 ≤ R → 4*(C+R) ≤ H →
      (∀ i j, (2:ℕ) • φ (P i j) ≠ 0) →
      (∀ i j, markedX (φ (P i j)) = algebraMap K F (u i j)) →
      (∀ i j, markedY (φ (P i j)) = algebraMap K F (t i j)) →
      (ok → ∀ i, ‖w.embedding (markedX (φ (Q i)))‖ ≤ exp R) →
      (ok → ∀ i j, ‖w.embedding (markedX (φ (Q i + P i j)))‖ ≤ exp R) →
      (ok → ∀ i j, ‖w.embedding (markedX (φ (Q i - P i j)))‖ ≤ exp R) →
      (ok → ∀ i, ‖w.embedding (markedX (φ (a i)))‖ ≤ exp R) →
      (ok → ∀ i, ‖w.embedding (B i)‖ ≤ exp H) →
      (ok → ∀ i j, ‖w.embedding (U.Y i j)‖ ≤ exp H ∧ ‖w.embedding ((U.Y i j)⁻¹)‖ ≤ exp H) →
      (∀ i, ‖w.embedding (ratio (point ok U) i)‖ ≤ exp H) ∧
      (∀ i, ‖w.embedding (ratio (point ok V) i)‖ ≤ exp H) := by
  obtain ⟨C,hC,h⟩ := actualArchJoinPhysical g₂ g₃ u t
  obtain ⟨D,_,k⟩ := actualArchJoinPhysical (J:=NoLabels) g₂ g₃
    (fun _ j => j.elim) (fun _ j => j.elim)
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro F _ _ _ N _ w r A Z _ _ φ inj base mark z a b B c R H ok Q P U V hR hH hn hu ht hx hp hm ha hv hy
  constructor
  · refine h F w r φ inj Q P (manyNodeMarkedVector B) c ok R H hR ?_ hn hu ht ?_ hx hp hm ?_ hy
    · exact le_trans (by gcongr; exact le_max_left _ _) hH
    · intro hg
      exact (combined_good _ _ _).mpr ⟨hg.1,fun _ j => hg.2.2 j⟩
    · intro hg i
      rcases i with i|⟨_|_,j⟩
      · exact hv hg (.inl i)
      · exact hv hg (.inr (true,j))
      · exact hv hg (.inr (true,j))
  · have emptyEq : (fun (_ : Fin 2) (j : Empty) => φ (j.elim : A)) =
        (fun (_ : Fin 2) (j : Empty) => (j.elim : Point ((markedShort g₂ g₃).baseChange F))) := by
      funext i j
      exact j.elim
    unfold V
    rw [← emptyEq]
    refine k F w r φ inj a (fun _ j => j.elim) (fun i => B (.inr (false,i)))
      (fun _ j => j.elim) ok R H hR ?_ (fun _ j => j.elim) (fun _ j => j.elim)
      (fun _ j => j.elim) ?_ ha (fun _ _ j => j.elim) (fun _ _ j => j.elim)
      (fun hg i => hv hg (.inr (false,i))) (fun _ _ j => j.elim)
    · exact le_trans (by gcongr; exact le_max_right _ _) hH
    · exact fun hg i => ⟨hg.2.1 i,fun j => j.elim⟩
#print axioms actualArchJoinDouble
end Q484.HeightFull
