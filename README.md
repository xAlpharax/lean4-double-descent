# Formalizarea Matematică a Fenomenului Double Descent (Lean 4)

Acest repository conține demonstrațiile formale scrise în [Lean 4](https://leanprover.github.io/) care însoțesc lucrarea de licență: **"Rețele Neurale și Fenomenul de Deep Double Descent"**.

Scopul acestui cod este de a verifica automatizat, cu rigoare absolută, teoremele fundamentale din teoria învățării statistice și algebra liniară prezentate în lucrare.

## 📂 Structura Fișierelor

Toate fișierele compilează cu succes (`No goals`) folosind biblioteca `Mathlib4`.

### Capitolul 2: Teoria Învățării și Probabilități
* `thesis_cap2_bv.lean` - Descompunerea Bias-Varianță.
* `thesis_cap2_markov.lean` - Inegalitatea lui Markov.
* `thesis_cap2_chernoff.lean` - Marginea lui Chernoff.
* `thesis_cap2_hoeffding.lean` - Lema lui Hoeffding.
* `thesis_cap2_jensen.lean` - Inegalitatea lui Jensen.
* `thesis_cap2_interschimb.lean` - Interschimbarea supremului cu valoarea așteptată.

### Capitolul 3 & 4: Algebră Liniară și Rețele Neurale
* `thesis_cap3_marginire_lip.lean` - Mărginirea Lipschitz a rețelelor.
* `thesis_cap3_transpose_lemma.lean` - Proprietățile matricei A^T A.
* `thesis_cap3_degenerare_hessian.lean` - Degenerarea Hessianului la interpolare.
* `thesis_cap4_trace.lean` - Invarianța ciclică a urmei.

### Capitolul 5: Regularizare Implicită
* `thesis_cap5_min_norm.lean` - Proprietatea de normă minimă a pseudo-inversei.
* `thesis_cap5.lean` - Convergența Gradient Descent în imaginea matricei de date.

## 🚀 Cum se rulează
1. Instalați [elan](https://leanprover-community.github.io/get_started.html).
2. Clonați acest repository.
3. Rulați `lake exe cache get` pentru a descărca Mathlib.
4. Deschideți folderul în VSCode cu extensia Lean 4 instalată.
