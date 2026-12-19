import ZilberPink.ZLFlow
import ZilberPink.ZLMax
import ZilberPink.ZLWordHeight

/-!
# The exact low locus in affine coordinates

Choose a single smooth implicit germ at each center. Every low
sequence vanishing at the centers on the ultrafilter vanishes
on these germs on the ultrafilter. The exceptional indices may
depend on the sequence. No gap is needed for exact zeros.
-/

namespace ZilberPink.Precision.Locus

open Filter MvPolynomial Coordinates Separation
open scoped Topology
noncomputable section

variable {n : ℕ}

private theorem last_zero {I : Type} (A : I → PolyField n) (p : JetRing n) (x : Vec n)
    (he : eval x p = 0) (v : List I) (hv : eval x (word A p v) ≠ 0) :
    ∃ i w, w.length ≤ v.length ∧ eval x (word A p w) = 0 ∧
      eval x (lieDerivative (A i) (word A p w)) ≠ 0 := by
  induction v with
  | nil => exact (hv he).elim
  | cons i v ih =>
    by_cases h : eval x (word A p v) = 0
    · exact ⟨i,v,Nat.le_succ _,h,hv⟩
    obtain ⟨j,w,hw,h₀,h'⟩ := ih h
    exact ⟨j,w,hw.trans (Nat.le_succ _),h₀,h'⟩

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} (M : MaximalSystem L u x)

def MaximalSystem.chart (a : ℕ) : Chart M.s (M.p a) (x a) :=
  Classical.choice (exists_chart M.s (M.det a))

theorem MaximalSystem.words_zero (hu : Tendsto u (L : Filter ℕ) atTop)
    {q : ℕ → JetRing n} (hq : LowHeight L u q)
    (he : ∀ᶠ a in (L : Filter ℕ), eval (x a) (q a) = 0) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w, eval (x a) (word (tangentFields M.s (M.p a)) (q a) w) = 0 := by
  classical
  let A := fun a => tangentFields M.s (M.p a)
  have hA (i j) : LowHeight L u (fun a => A a i j) := by
    by_cases h : i ∈ M.s
    · simpa only [A,tangentFields,if_pos h,Pi.zero_apply] using lowHeight_zero (I := Fin n) hu
    simpa only [A,tangentFields,if_neg h] using M.low_fields hu i j
  let f (a : ℕ) : Option (Fin n × Fin n) → JetRing n := fun ij =>
    ij.elim (q a) (fun ij => A a ij.1 ij.2)
  have hf (ij) : LowHeight L u (fun a => f a ij) := by
    cases ij with
    | none => exact hq
    | some ij => exact hA ij.1 ij.2
  obtain ⟨b,hb,hb'⟩ := exists_common_budget hu hf
  let T := fun a => wordBound n (b a) (n+1)
  have hT : Subpower L T u := subpower_wordBound hu hb n (n+1)
  by_contra hn
  have hex : ∀ᶠ a in (L : Filter ℕ), ∃ w, eval (x a) (word (A a) (q a) w) ≠ 0 := by
    simpa only [not_forall] using Ultrafilter.eventually_not.mpr hn
  let P := fun a i w => w.length ≤ T a ∧ eval (x a) (word (A a) (q a) w) = 0 ∧
    eval (x a) (lieDerivative (A a i) (word (A a) (q a) w)) ≠ 0
  have hP : ∀ᶠ a in (L : Filter ℕ), ∃ i w, P a i w := by
    filter_upwards [hb',he,hex] with a ha he' hx
    obtain ⟨_,_,_,_,_,_,hd⟩ := ha
    obtain ⟨v,hv,h⟩ := exists_short_word (A a) (q a) (hd none).1 (fun i j => (hd (some (i,j))).1) hx
    obtain ⟨i,w,hw,h₀,h'⟩ := last_zero (A a) (q a) (x a) he' v h
    exact ⟨i,w,hw.trans hv,h₀,h'⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp hP
  choose w hw using show ∀ a, ∃ w, (∃ w, P a i w) → P a i w by
    intro a
    by_cases h : ∃ w, P a i w
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨[],fun hv => (h hv).elim⟩
  have ht := hi.mono (fun a h => hw a h)
  have hlen : Subpower L (fun a => (w a).length) u := fun k =>
    (ht.and (hT k)).mono (fun _ h => (Nat.pow_le_pow_left h.1.1 _).trans h.2)
  have hm := lowHeight_word hu hq hA hlen
  have hi' : i ∉ M.s := by
    intro h
    obtain ⟨a,_,_,ha⟩ := ht.exists
    simp [A,tangentFields,h,lieDerivative] at ha
  have hz := M.derivative_zero hm (ht.mono (fun _ h => h.2.1)) i hi'
  obtain ⟨a,h,h'⟩ := (ht.and hz).exists
  apply h.2.2
  simpa only [A,tangentFields,if_neg hi'] using h'

theorem MaximalSystem.exactLocus (hu : Tendsto u (L : Filter ℕ) atTop) (q : ℕ → JetRing n)
    (hq : LowHeight L u q) (he : ∀ᶠ a in (L : Filter ℕ), eval (x a) (q a) = 0) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ t in 𝓝 0, eval ((M.chart a).c t) (q a) = 0 :=
  (M.words_zero hu hq he).mono fun a h => (M.chart a).zero_of_words h

theorem MaximalSystem.local_zero (hu : Tendsto u (L : Filter ℕ) atTop) (q : ℕ → JetRing n)
    (hq : LowHeight L u q) (he : ∀ᶠ a in (L : Filter ℕ), eval (x a) (q a) = 0) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ y in 𝓝 (x a), (∀ i ∈ M.s, eval y (M.p a i) = 0) → eval y (q a) = 0 := by
  filter_upwards [M.exactLocus hu q hq he,M.system.zero] with a ha hz
  let C := M.chart a
  have ht : Tendsto C.q (𝓝 (x a)) (𝓝 0) := C.zero ▸ C.back.continuousAt.tendsto
  filter_upwards [C.recovers,ht.eventually ha] with y hy he' hv
  have hm : values (M.p a) y - values (M.p a) (x a) ∈ free M.s := by
    intro i hi
    exact sub_eq_zero.mpr ((hv i hi).trans (hz i hi).symm)
  rwa [hy hm] at he'

end
end ZilberPink.Precision.Locus
