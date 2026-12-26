import ZilberPink.Spectrum.Presentations.Closure
import ZilberPink.YYMesh

/-!
# The law of a finite join of shifted meets

Insert the shifts in increasing order. To compute the increment
at q, the old join and the threshold together meet the new term
at a single pair of shifts. The valuation identity then gives a
difference of two calls. The same calculation on the real line
allows integration against the given relative law, with no
boundedness assumption on the two lattice points.

See §B3 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
open MeasureTheory Transport
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {X : Type*} [Lattice X] (T : Shifted L X)

def mesh (x y : X) (M : Mesh) :=
  M.points.sup' ⟨0,M.zero_mem⟩ (fun r => T.sh r x ⊓ T.sh (-r) y)

variable {T} in
def Tails.mesh {O x y : X} (H : T.Tails O x) (K : T.Tails O y) (M : Mesh) :
    T.Tails O (T.mesh x y M) := by
  apply Classical.choice
  refine Finset.sup'_induction _ _ (p:=fun u => Nonempty (T.Tails O u)) ?_ ?_
  · rintro _ ⟨h⟩ _ ⟨k⟩
    exact ⟨h.sup k⟩
  exact fun r _ => ⟨(H.shift r).inf (K.shift (-r))⟩

/-! ## Increment for two oppositely ordered chains -/

section
variable {G : Type*} [AddCommGroup G] (v : X → G) (f g : ℝ → X)

private def hull (s : ℝ) (S : Finset ℝ) : X :=
  if h : S.Nonempty then f s ⊔ S.sup' h (fun q => f q ⊓ g q) else f s

private theorem hull_le (s : ℝ) (S : Finset ℝ) (z : X) :
    hull f g s S ≤ z ↔ f s ≤ z ∧ ∀ r ∈ S, f r ⊓ g r ≤ z := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp [hull]
  simp [hull,h,Finset.sup'_le_iff]

private theorem hull_insert (s q : ℝ) (S : Finset ℝ) :
    hull f g s (insert q S) = hull f g s S ⊔ (f q ⊓ g q) := by
  apply eq_of_forall_ge_iff
  intro z
  simp only [hull_le,Finset.forall_mem_insert,sup_le_iff]
  tauto

private def peak (s : ℝ) (S : Finset ℝ) := (insert s S).max' (Finset.insert_nonempty _ _)

private theorem hull_meet (hf : Monotone f) (hg : Antitone g)
    (s q : ℝ) (S : Finset ℝ) (hq : ∀ r ∈ S, r < q) :
    hull f g s S ⊓ (f q ⊓ g q) = f (min q (peak s S)) ⊓ g q := by
  let p := peak s S
  let u := hull f g s S
  have hu : u ≤ f p := (hull_le f g s S _).mpr
    ⟨hf (Finset.le_max' _ _ (Finset.mem_insert_self _ _)),fun r hr =>
      inf_le_left.trans (hf (Finset.le_max' _ _ (Finset.mem_insert_of_mem hr)))⟩
  have hl : f p ⊓ g q ≤ u := by
    have h := (hull_le f g s S _).mp le_rfl
    have hp : p ∈ insert s S := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hp with e | e
    · exact inf_le_left.trans (e ▸ h.1)
    exact (inf_le_inf_left _ (hg (hq p e).le)).trans (h.2 p e)
  have hm : f (min q p) = f q ⊓ f p := by
    rcases le_total q p with h | h
    · rw [min_eq_left h, inf_of_le_left (hf h)]
    rw [min_eq_right h, inf_of_le_right (hf h)]
  rw [hm]
  exact le_antisymm
    (le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hu)) (inf_le_right.trans inf_le_right))
    (le_inf ((inf_le_inf_right _ inf_le_right).trans hl) (inf_le_inf_right _ inf_le_left))

private def charge (s : ℝ) (S : Finset ℝ) := v (hull f g s S) - v (f s)

private theorem charge_insert (hf : Monotone f) (hg : Antitone g)
    (hv : ∀ x y, v (x ⊔ y) + v (x ⊓ y) = v x + v y)
    (d : ℝ → G) (hd : ∀ a b, v (g b) - v (f a ⊓ g b) = d (a+b))
    (s q : ℝ) (S : Finset ℝ) (hq : ∀ r ∈ S, r < q) :
    charge v f g s (insert q S) =
      charge v f g s S + d (min q (peak s S) + q) - d (q+q) := by
  have e := eq_sub_of_add_eq (hv (hull f g s S) (f q ⊓ g q))
  rw [hull_meet f g hf hg s q S hq] at e
  unfold charge
  rw [hull_insert,e,← hd,← hd]
  abel

end

/-! ## Integrating the increments -/

private def scalar (s : ℝ) (S : Finset ℝ) (z : ℝ) := charge id id (z-·) s S

private theorem scalar_insert (s q : ℝ) (S : Finset ℝ) (hq : ∀ r ∈ S, r < q) :
    scalar s (insert q S) =
      scalar s S + Law.excess false (min q (peak s S) + q) - Law.excess false (q+q) := by
  funext z
  have he (a b : ℝ) : z-b - min a (z-b) = Law.excess false (a+b) z := by
    change _ = max (z-(a+b)) 0
    rcases le_total a (z-b) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    rw [min_eq_right h, max_eq_right (by linarith),sub_self]
  exact charge_insert id id (z-·) monotone_id (fun _ _ h => sub_le_sub_left h z)
    max_add_min (fun t => Law.excess false t z) he s q S hq

variable (x y : X)
local notation "c" => Asymptotic.const (L : Filter α)

private theorem call_charge (P : Law) (h : ∀ t, T.call x y t = c (P.test false t))
    (s : ℝ) (S : Finset ℝ) :
    Integrable (scalar s S) P.μ ∧
      charge T.v (fun r => T.sh r x) (fun r => T.sh (-r) y) s S = c (∫ z, scalar s S z ∂P.μ) := by
  let f r := T.sh r x
  let g r := T.sh (-r) y
  have hg : Antitone g := fun _ _ h => T.order y (neg_le_neg h)
  have hd (a b : ℝ) : T.v (g b) - T.v (f a ⊓ g b) = T.call x y (a+b) := by
    rw [← gain_meet, ← T.gain_shift _ _ b]
    simp only [f,g,T.add,add_neg_cancel,T.zero,add_comm b a,call]
  induction S using Finset.induction_on_max with
  | empty =>
    have he : scalar s ∅ = 0 := funext fun _ => by simp [scalar,charge,hull]
    rw [he]
    exact ⟨integrable_const 0, by simp [charge,hull]⟩
  | insert q S hq ih =>
    let a := min q (peak s S) + q
    have ha := P.excess_integrable false a
    have hb := P.excess_integrable false (q+q)
    rw [scalar_insert s q S hq]
    refine ⟨(ih.1.add ha).sub hb, ?_⟩
    rw [charge_insert T.v f g (T.order x) hg T.val (T.call x y) hd s q S hq, ih.2,
      integral_sub' (ih.1.add ha) hb, integral_add' ih.1 ha, map_sub, map_add, h, h]
    rfl

theorem call_mesh (M : Mesh) (P : Law) (h : ∀ t, T.call x y t = c (P.test false t)) (s : ℝ) :
    T.call x (T.mesh x y M) s = c (∫ z, max (M.height z - s) 0 ∂P.μ) := by
  have he := (T.call_charge x y P h s M.points).2
  have hm : M.points.Nonempty := ⟨0,M.zero_mem⟩
  have hs (z) : scalar s M.points z = max (M.height z - s) 0 := by
    simp only [scalar,charge,hull,dif_pos hm,id_eq]
    change max s (M.height z) - s = _
    rw [← max_sub_sub_right,sub_self,max_comm]
  simp only [hs,charge,hull,dif_pos hm] at he
  exact he

end
end ZilberPink.Spectrum.Presentation.Shifted
