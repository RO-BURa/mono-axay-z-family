[English](README.md) | **한국어**

# 논문 초고 (영어) + 한국어 요약

`axay_asymptotic.tex` / `axay_asymptotic.pdf` — *Monochromatic solutions of ax + ay = z: the first three terms as a → ∞, with a formal proof* (초고, 2026-12-10, 22쪽, 영어).

**한국어 요약(4쪽):** `axay_asymptotic_summary_ko.pdf` (원본 `axay_asymptotic_summary_ko.tex`). 결과, 증명의 흐름, Lean 대응을 담았고, 정리 번호는 영어 원본과 같습니다. 증명 전문의 한국어판은 `../asymptotic/PROOF_ASYMPTOTIC.md`와 `../asymptotic/SECOND_ORDER.md`입니다.

**내용.**
- 주정리: 정수 a ≥ 65536과 모든 n에 대해 (1 − 800/a)·n²/(8a⁶) − 4n ≤ M_a(n) ≤ n²/(8a⁶).
- 정리 1.3 (다음 두 항): 정수 a ≥ 32768과 모든 n에 대해 M_a(n) ≥ (1 − 1/(2a) + 1/(2a²) − 2/a³)·n²/(8a⁶) − 4n.
- 증명 전체(이산 → 연속 환원, 안정성 보조정리, 충전 보조정리 C·H·R, 사다리, 경우 나누기).
- Lean 형식화 설명과 대응표(`mono-axay-z-asymptotic-lean4`).
- 9절: 배수가 아닌 수가 문턱으로 칠해진 부류에서 둘째 항 −1/(2a)를 증명합니다.
  - 명제 9.1: 배수의 첫 경계만 옮긴 간단한 색칠이 8a²J ≤ 1 − 1/(2a+5)를 줍니다. 그래서 전체 최솟값도 8a²J_min ≤ 1 − 1/(2a+5)입니다.
  - 명제 9.2: 문턱 부류에서는 8a²J ≥ 1 − 1/(2a) − 1.001/a²입니다(a ≥ 8192).
  - 두 명제와 극한 a(1 − 8a²J_min,문턱) → 1/2를 모두 Lean으로 검증했습니다. g*의 값 J(g*) = a/D만 기호 계산입니다.
  - 자세한 한국어 판은 `../asymptotic/SECOND_ORDER.md`입니다.
- 10절: 모든 색칠의 둘째 항.
  - 정리 10.1: 모든 실수 a ≥ 32768과 모든 색칠에서 8a²J ≥ 1 − 1/(2a) − 1/a³입니다. 그래서 1 − 1/(2a) − 1/a³ ≤ 8a²J_min ≤ 1 − 1/(2a+5)이고 a(1 − 8a²J_min) → 1/2입니다.
  - 문턱을 균형점 γ(Q(2γ) = γ)에서 잽니다. 거기서는 반쪽 정사각형 하한이 항등식(보조정리 10.4)이 되어, 모든 결함에 γ까지 거리의 두 배를 정확히 매깁니다. 명제 10.5와 먼 빨강 보조정리 10.6으로 증명을 마칩니다.
  - Lean으로 검증했습니다(`Asym.J_second_order`, `Asym.Mmin_lower_second`). 한국어 판은 `../asymptotic/SECOND_ORDER.md` §6입니다.
- 11절: 셋째 항.
  - 정리 11.1: 모든 실수 a ≥ 32768과 모든 색칠에서 8a²J ≥ 1 − 1/(2a) + 1/(2a²) − 2/a³입니다. 정리 1.3은 이것의 이산판입니다.
  - 명제 11.2: 두 문턱을 가진 색칠(배수는 [0, A), 배수가 아닌 수는 [0, B)에서 빨강)이 8a²J = 4a²/(4a² + 2a − 1)을 줍니다. 그래서 a²(8a²J_min − 1 + 1/(2a)) → 1/2입니다(따름정리 11.3).
  - 셋째 항은 균형점 아래의 파랑 배수가 균형점 위로 밀어낸 빨강의 비용입니다(보조정리 11.4, 11.5).
  - Lean으로 검증했습니다(`Asym.J_third_order`, `Asym.Jmin_third_bounds`, `Asym.Jmin_third_order`, `Asym.Mmin_lower_third`). 한국어 판은 `../asymptotic/SECOND_ORDER.md` §7입니다.
- 추측 M_a(n) = n²/(a³D(a)) + O(n)과 a = 2, 3, 4의 동반 결과는 배경으로만 언급합니다.

**빌드.**

    pdflatex axay_asymptotic.tex
    pdflatex axay_asymptotic.tex
    xelatex axay_asymptotic_summary_ko.tex     # 한국어 요약
    xelatex axay_asymptotic_summary_ko.tex

영어 논문은 표준 TeX Live 패키지만 씁니다(amsart, hyperref, xurl, booktabs, enumitem, alltt, needspace). 한국어 요약은 XeLaTeX의 `fontspec`과 Noto Serif CJK KR, Noto Sans CJK KR, Noto Sans Mono CJK KR 글꼴이 필요합니다.

**내기 전에 정할 것.**
- 저자 이름과 소속: 지금은 `\author{RO-BURa}`입니다(파일 안의 `TODO` 주석).
- 감사의 글: AI 어시스턴트를 썼다는 문장을 넣어 두었습니다. arXiv 등은 AI 사용을 밝히도록 권합니다. 문구는 바꿔도 됩니다.
- 참고문헌: 서지 정보를 한 번 더 확인하세요. Costello–Elvin(J. Comb. 2023)과 De Loera 외(arXiv:2410.21651)는 원문에서 확인했고, 나머지는 표준 서지입니다.
