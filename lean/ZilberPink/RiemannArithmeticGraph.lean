import ZilberPink.RiemannArithmeticModel
import ZilberPink.RiemannModelNorm

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

structure Arrow (M : Model P n) (N : Model P m) where
  map : M.Ω → N.Ω
  continuous : Continuous map
  proj : ∀ x, N.π (map x) = M.π x

namespace Arrow

variable {M : Model P n} {N : Model P m} (H : Arrow M N)

theorem controlled {g : N.Ω → ℂ} (hg : N.S.Controlled g) : M.S.Controlled (g ∘ H.map) := by
  have hz : Sheets.z (π := N.π) ∘ H.map = Sheets.z (π := M.π) :=
    funext fun x => congrArg Subtype.val (H.proj x)
  refine ⟨fun x => ?_,hz ▸ hg.growth.pull H.map⟩
  obtain ⟨f,hf,he⟩ := hg.germ (H.map x)
  rw [H.proj] at hf
  let L := M.S.A.chart x
  have ht : Tendsto L.lift (𝓝 (M.π x).val) (𝓝 x) := by
    simpa only [L.recover (M.S.A.mem x)] using L.cont.tendsto (M.S.A.proj x)
  refine hf.congr ?_
  filter_upwards [ht.eventually (H.continuous.continuousAt.eventually he),
    L.open_domain.mem_nhds (L.project (M.S.A.mem x))] with z hh hm
  change f z = g (H.map (L.lift z))
  change g (H.map (L.lift z)) = f (N.π (H.map (L.lift z))).val at hh
  rw [hh,H.proj,show (M.π (L.lift z)).val = z from L.proj _ hm]

abbrev Index (n m : ℕ) := Fin (n+1) ⊕ Fin (m+1)
def coords (M : Model P n) (N : Model P m) (x : M.Ω) (y : N.Ω) : Index n m → ℂ :=
  Sum.elim (M.F.pos x) (N.F.pos y)

theorem controlled_coords (i : Index n m) : M.S.Controlled (fun x => coords M N x (H.map x) i) := by
  cases i with
  | inl i => exact M.F.controlled_pos i
  | inr j => exact H.controlled (N.F.controlled_pos j)

def equations : Set (MvPolynomial (Index n m) ℂ) :=
  {p | ∀ x, MvPolynomial.eval (coords M N x (H.map x)) p = 0}

/-- The graph is cut out by complex polynomial equations in the two coordinate tuples. -/
theorem graph_iff (x : M.Ω) (y : N.Ω) :
    H.map x = y ↔ ∀ p ∈ H.equations, MvPolynomial.eval (coords M N x y) p = 0 := by
  classical
  constructor
  · rintro rfl p hp; exact hp x
  intro ht
  let v := coords M N x y
  let u (x : M.Ω) := coords M N x (H.map x)
  by_contra hn
  have hd (a : M.Ω) : ∃ i, u a i ≠ v i := by
    by_contra! he
    have ha : a = x := M.F.pos_inj (funext fun i => he (.inl i))
    subst a
    exact hn (N.F.pos_inj (funext fun i => he (.inr i)))
  choose j hj using hd
  let t := M.π x
  let s := M.S.list t
  let p := ∏ i : M.S.I, (MvPolynomial.X (j (s i)) - MvPolynomial.C (u (s i) (j (s i))))
  have hp (w) : MvPolynomial.eval w p = ∏ i : M.S.I, (w (j (s i)) - u (s i) (j (s i))) := by simp [p]
  obtain ⟨q,hq⟩ := M.S.roots (Sheets.Controlled.polynomial H.controlled_coords p)
  let r := q.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (.inl 0 : Index n m))) p
  have he (w : Index n m → ℂ) :
      MvPolynomial.eval w r = q.eval₂ (Polynomial.evalRingHom (w (.inl 0))) (MvPolynomial.eval w p) := by
    have hc : (MvPolynomial.eval w).comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (.inl 0))) =
        Polynomial.evalRingHom (w (.inl 0)) := by ext <;> simp
    unfold r
    rw [Polynomial.hom_eval₂,hc]
  have hr : r ∈ H.equations := fun a => by
    rw [he]
    exact (hq (M.π a) _).mpr ⟨a,rfl,rfl⟩
  obtain ⟨a,ha,ha'⟩ := (hq t _).mp ((he v).symm.trans (ht r hr))
  obtain ⟨i,hi⟩ := M.S.list_surj ha
  change MvPolynomial.eval (u a) p = MvPolynomial.eval v p at ha'
  have h₀ : MvPolynomial.eval (u a) p = 0 := by
    rw [hp,← hi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have h₁ : MvPolynomial.eval v p ≠ 0 := by
    rw [hp]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hj (s i)).symm
  exact h₁ (ha'.symm.trans h₀)

end Arrow

end
end ZilberPink.RiemannCover
