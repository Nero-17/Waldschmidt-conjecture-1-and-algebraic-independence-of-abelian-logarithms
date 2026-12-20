import Q484.HeightFull.MarkedUnitFiniteWindows
import Q484.HeightFull.MarkedUnitWindowDivision

namespace Q484.Height.MarkedUnit
variable {F G B : Type} [Field F] [AddCommGroup G] [AddCommGroup B]
  (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
  (W : B → G) (hW : ∀ x, p (W x) = x)

theorem finite_window_division (T : Set B) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : B) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → B) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B) (D : Set B),
      D.Finite ∧ 0 ∉ D ∧ ∀ (v : AbsoluteValue F ℝ) (Bad : B → Prop),
      (∀ x ∈ D, ¬ Bad x) → (∀ x y, Bad x → Bad y → x-y ∉ D) →
      ∀ (M H : ℝ), 0 ≤ M → 0 ≤ H →
      (∀ i j k r, |modulus v (sectionConstant p κ W hW
        (a i) (a j) (a k) (d i j k r))| ≤ M) →
      (∀ u w, clears T Bad u → clears T Bad w → clears T Bad (u+w) →
        |modulus v (sectionFactor p κ W hW u w)| ≤ H) →
      ∀ (Y₀ Y : G) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • Y₀ →
      ∃ i j : Fin 4, clears T Bad (p Y₀-a i) ∧ clears T Bad (p Y-a j) ∧
        clears T Bad (a j) ∧
        |modulus v (markedCoordinate p κ W hW Y)| ≤
          |modulus v (sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW)
            (a i) Y₀)| + 2*(M+4*H) +
          |modulus v (sectionFactor p κ W hW (a j) (p Y - a j))| := by
  obtain ⟨a,d,D,hfin,hnz,works⟩ := finite_windows T hT hneg A hA
  refine ⟨a,d,D,hfin,hnz,?_⟩
  intro v Bad fixed sep M H hM hH constants law Y₀ Y N m hn hm he
  obtain ⟨pick,centres,away,aux⟩ := works Bad fixed sep
  choose c hc using pick
  exact ⟨c (p Y₀),c (p Y),hc _,hc _,centres _,
    window_division_bound p κ W hW v (clears T Bad) a (c ∘ p) (fun x => hc (p x))
      d away aux M H hM hH constants law Y₀ Y N m hn hm he⟩

#print axioms finite_window_division
end Q484.Height.MarkedUnit
